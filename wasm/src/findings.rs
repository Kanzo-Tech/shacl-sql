//! A validation report as the groups of findings a UI lists: results sharing a constraint, a
//! path and a severity, counted, with their focus nodes as places and a few in full. The
//! grouping is done here, so a corpus with many results crosses to JavaScript as its groups.

use std::collections::{HashMap, HashSet};

use rudof_rdf::rdf_core::SHACLPath;
use rudof_rdf::rdf_core::term::Object;
use rudof_rdf::rdf_core::term::literal::ConcreteLiteral;
use prefixmap::IriRef;
use serde::{Deserialize, Serialize};
use shacl_sql::algebra::Unchecked;
use shacl_sql::validator::report::{ValidationReport, ValidationResult};
use tsify::Tsify;

/// How many findings a group keeps in full when the caller does not say.
const SAMPLE: usize = 3;

/// An RDF term as JavaScript reads it (RDF/JS's `termType` and `value`).
#[derive(Tsify, Serialize, Deserialize, Clone, PartialEq, Debug)]
pub struct TermValue {
    #[serde(rename = "termType")]
    pub term_type: String,
    pub value: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub datatype: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub language: Option<String>,
}

impl TermValue {
    fn of(kind: &str, value: impl Into<String>) -> Self {
        TermValue {
            term_type: kind.into(),
            value: value.into(),
            datatype: None,
            language: None,
        }
    }
}

/// `o` as a [`TermValue`]; a triple term, which no form reads, as its N-Triples.
pub fn term(o: &Object) -> TermValue {
    match o {
        Object::Iri(iri) => TermValue::of("NamedNode", iri.as_str()),
        Object::BlankNode(label) => TermValue::of("BlankNode", label.as_str()),
        Object::Literal(literal) => literal_term(literal),
        other => TermValue::of("Literal", other.to_string()),
    }
}

fn literal_term(literal: &ConcreteLiteral) -> TermValue {
    let language = literal.lang().map(|l| l.to_string());
    let datatype = match language {
        Some(_) => None,
        None => Some(match literal.datatype() {
            IriRef::Iri(iri) => iri.as_str().to_owned(),
            prefixed => prefixed.to_string(),
        }),
    };
    TermValue {
        term_type: "Literal".into(),
        value: literal.lexical_form(),
        datatype,
        language,
    }
}

/// A message in one language; `""` is the untagged one.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
pub struct LangString {
    pub value: String,
    pub language: String,
}

/// A shape the engine did not check, and why.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
pub struct UncheckedShape {
    pub shape: TermValue,
    pub reason: String,
}

pub fn unchecked(unchecked: &[Unchecked]) -> Vec<UncheckedShape> {
    unchecked
        .iter()
        .map(|u| UncheckedShape {
            shape: term(&u.shape),
            reason: u.reason.to_string(),
        })
        .collect()
}

/// How bad a finding is. `sh:Violation` and `sh:Warning` are themselves; `sh:Info`, SHACL 1.2's
/// `sh:Debug` and `sh:Trace`, and a shape's own severity are `info`.
#[derive(Tsify, Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Violation,
    Warning,
    Info,
}

impl Severity {
    fn of(severity: &shacl::types::Severity) -> Self {
        match severity {
            shacl::types::Severity::Violation => Severity::Violation,
            shacl::types::Severity::Warning => Severity::Warning,
            _ => Severity::Info,
        }
    }
}

/// The rule a finding breaks: a stable `id` and a `label` a reader reads.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rule {
    pub id: String,
    pub label: String,
}

/// One finding: one result, at one place.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct Finding<Place> {
    pub severity: Severity,
    pub message: String,
    pub rule: Rule,
    pub place: Place,
}

/// Many findings sharing a rule, a place's path and a severity: `count` of them, at `places`, of
/// which `sample` are a few in full.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct FindingGroup<Place> {
    pub rule: Rule,
    pub severity: Severity,
    pub message: String,
    pub count: usize,
    pub places: Vec<Place>,
    pub sample: Vec<Finding<Place>>,
}

/// Where in RDF data a finding is: its focus node, its path (as [`path_key`] writes it, absent
/// for a node-level result) and the offending value, when there is one.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct RdfPlace {
    pub focus: TermValue,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<TermValue>,
}

/// A group of findings in RDF data, with the shape and constraint component it came from. Its
/// `places` are its focus nodes, each once, in the order the report gave them.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct RdfFindingGroup {
    #[serde(flatten)]
    pub group: FindingGroup<RdfPlace>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_shape: Option<TermValue>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_constraint_component: Option<String>,
}

/// A validation as groups of findings, the worst and largest first.
// `hashmap_as_object`: a flattened struct serializes as a map, which must reach JavaScript as a
// plain object.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
#[tsify(hashmap_as_object)]
pub struct RdfFindingGroups {
    pub conforms: bool,
    pub groups: Vec<RdfFindingGroup>,
    pub unchecked: Vec<UncheckedShape>,
}

/// How findings are worded and sampled.
#[derive(Tsify, Serialize, Deserialize, Clone, Default, Debug)]
pub struct FindingOptions {
    /// The reader's languages, preferred first (`navigator.languages`): a message is the first
    /// of them the result has (`en` answers `en-GB`), else the untagged one, else English, else
    /// any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub languages: Option<Vec<String>>,
    /// How many findings each group keeps in full; 3 when omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sample: Option<usize>,
}

/// A path as one string: each IRI whole, `^` an inverse, `(a/b)` a sequence, `(a|b)` an
/// alternative, and `*`, `+`, `?` after a quantified one.
pub fn path_key(path: &SHACLPath) -> String {
    path_with(path, &|iri| iri.to_owned())
}

/// [`path_key`] with each IRI by its last segment: what a reader reads.
fn path_label(path: &SHACLPath) -> String {
    path_with(path, &|iri| local(iri).to_owned())
}

fn path_with(path: &SHACLPath, iri: &dyn Fn(&str) -> String) -> String {
    let all = |paths: &[SHACLPath], sep: &str| paths.iter().map(|p| path_with(p, iri)).collect::<Vec<_>>().join(sep);
    match path {
        SHACLPath::Predicate { pred } => iri(pred.as_str()),
        SHACLPath::Inverse { path } => format!("^{}", path_with(path, iri)),
        SHACLPath::Sequence { paths } => format!("({})", all(paths, "/")),
        SHACLPath::Alternative { paths } => format!("({})", all(paths, "|")),
        SHACLPath::ZeroOrMore { path } => format!("{}*", path_with(path, iri)),
        SHACLPath::OneOrMore { path } => format!("{}+", path_with(path, iri)),
        SHACLPath::ZeroOrOne { path } => format!("{}?", path_with(path, iri)),
    }
}

/// The last segment of an IRI: what a reader calls the property or the type.
fn local(iri: &str) -> &str {
    let tail = &iri[iri.rfind(['#', '/']).map_or(0, |i| i + 1)..];
    if tail.is_empty() { iri } else { tail }
}

/// A shape's node as `Shapes.model()` names it: its IRI, or `_:` and a blank node's label.
pub fn shape_id(node: &TermValue) -> String {
    match node.term_type.as_str() {
        "BlankNode" => format!("_:{}", node.value),
        _ => node.value.clone(),
    }
}

/// One result, as findings read it.
struct Entry {
    focus: TermValue,
    path: Option<String>,
    path_label: Option<String>,
    value: Option<TermValue>,
    messages: Vec<LangString>,
    severity: Severity,
    component: Option<String>,
    source: Option<TermValue>,
}

impl Entry {
    fn of(r: &ValidationResult) -> Self {
        Entry {
            focus: term(r.focus_node()),
            path: r.path().map(path_key),
            path_label: r.path().map(path_label),
            value: r.value().map(term),
            messages: r
                .message()
                .messages()
                .iter()
                .map(|(lang, value)| LangString {
                    value: value.clone(),
                    language: lang.as_ref().map(|l| l.to_string()).unwrap_or_default(),
                })
                .collect(),
            severity: Severity::of(r.severity()),
            component: match r.constraint_component() {
                Object::Iri(iri) => Some(iri.as_str().to_owned()),
                _ => None,
            },
            source: r.source().map(term),
        }
    }

    /// The rule the result breaks: its source shape and constraint component, which identify
    /// the constraint; read as "path · Constraint".
    fn rule(&self) -> Rule {
        let component = self.component.as_deref().unwrap_or("");
        let id = format!("{}|{component}", self.source.as_ref().map(shape_id).unwrap_or_default());
        let name = local(component);
        let name = name.strip_suffix("ConstraintComponent").filter(|n| !n.is_empty()).unwrap_or(name);
        let label = [self.path_label.as_deref().unwrap_or(""), name]
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join(" · ");
        Rule {
            label: if label.is_empty() { id.clone() } else { label },
            id,
        }
    }

    fn finding(&self, rule: Rule, languages: &[String]) -> Finding<RdfPlace> {
        Finding {
            severity: self.severity,
            message: word(&self.messages, languages).unwrap_or_else(|| rule.label.clone()),
            rule,
            place: RdfPlace {
                focus: self.focus.clone(),
                path: self.path.clone(),
                value: self.value.clone(),
            },
        }
    }
}

/// The primary subtag of a language tag, lowercased: `en` of `en-GB`.
fn primary(tag: &str) -> String {
    tag.split(['-', '_']).next().unwrap_or("").to_ascii_lowercase()
}

/// The message for a reader of `languages`: the first language the result has, exactly and
/// then by primary subtag; else the untagged message, else English, else the first.
fn word(messages: &[LangString], languages: &[String]) -> Option<String> {
    let exact = |tag: &str| messages.iter().find(|m| m.language.eq_ignore_ascii_case(tag));
    languages
        .iter()
        .find_map(|l| {
            exact(l).or_else(|| {
                let want = primary(l);
                messages.iter().find(|m| !m.language.is_empty() && primary(&m.language) == want)
            })
        })
        .or_else(|| exact(""))
        .or_else(|| exact("en"))
        .or_else(|| messages.first())
        .map(|m| m.value.clone())
}

/// The report's results grouped by source shape, constraint component, path and severity; the
/// worst first, then the largest, then by rule and path.
pub fn groups(report: &ValidationReport, options: &FindingOptions) -> RdfFindingGroups {
    let languages = options.languages.as_deref().unwrap_or_default();
    let sample = options.sample.unwrap_or(SAMPLE);
    let mut index: HashMap<(String, Option<String>, Severity), usize> = HashMap::new();
    let mut groups: Vec<(RdfFindingGroup, HashSet<(String, String)>)> = Vec::new();
    for entry in report.results().iter().map(Entry::of) {
        let rule = entry.rule();
        let key = (rule.id.clone(), entry.path.clone(), entry.severity);
        let at = *index.entry(key).or_insert_with(|| {
            groups.push((
                RdfFindingGroup {
                    group: FindingGroup {
                        rule: rule.clone(),
                        severity: entry.severity,
                        message: entry.finding(rule.clone(), languages).message,
                        count: 0,
                        places: Vec::new(),
                        sample: Vec::new(),
                    },
                    source_shape: entry.source.clone(),
                    source_constraint_component: entry.component.clone(),
                },
                HashSet::new(),
            ));
            groups.len() - 1
        });
        let (group, seen) = &mut groups[at];
        let group = &mut group.group;
        group.count += 1;
        if group.sample.len() < sample {
            group.sample.push(entry.finding(rule, languages));
        }
        if seen.insert((entry.focus.term_type.clone(), entry.focus.value.clone())) {
            group.places.push(RdfPlace {
                focus: entry.focus.clone(),
                path: entry.path.clone(),
                value: None,
            });
        }
    }
    let mut groups: Vec<RdfFindingGroup> = groups.into_iter().map(|(g, _)| g).collect();
    groups.sort_by(|a, b| {
        let (a, b) = (&a.group, &b.group);
        a.severity
            .cmp(&b.severity)
            .then(b.count.cmp(&a.count))
            .then_with(|| a.rule.id.cmp(&b.rule.id))
            .then_with(|| a.places[0].path.cmp(&b.places[0].path))
    });
    RdfFindingGroups {
        conforms: report.conforms(),
        groups,
        unchecked: unchecked(report.unchecked()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lang(language: &str, value: &str) -> LangString {
        LangString {
            value: value.into(),
            language: language.into(),
        }
    }

    #[test]
    fn a_message_is_the_readers_language_then_untagged_then_english() {
        let m = [lang("en", "Missing"), lang("es", "Falta"), lang("", "plain")];
        let w = |l: &[&str]| word(&m, &l.iter().map(|s| s.to_string()).collect::<Vec<_>>());
        assert_eq!(w(&["es"]).as_deref(), Some("Falta"));
        assert_eq!(w(&["es-ES", "en"]).as_deref(), Some("Falta"));
        assert_eq!(w(&["fr", "EN-gb"]).as_deref(), Some("Missing"));
        assert_eq!(w(&["fr"]).as_deref(), Some("plain"));
        assert_eq!(word(&m[..2], &["fr".into()]).as_deref(), Some("Missing"));
        assert_eq!(word(&[], &[]), None);
    }
}
