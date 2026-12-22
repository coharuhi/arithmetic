"""Check deep links and the mathematical paths a reader needs to inspect."""
from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote


class Index(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []
        self.edges = defaultdict(set)
        self.current = None
        self.signature = False
        self.summaries = defaultdict(set)
        self.in_summary = False

    def handle_starttag(self, tag, attrs):
        keys = dict(attrs)
        ident = keys.get("id")
        if ident:
            if ident in self.ids:
                raise ValueError(f"Duplicate anchor {ident}")
            self.ids.add(ident)
        if tag == "article":
            self.current = ident
        if tag == "summary":
            self.in_summary = True
        if tag == "pre":
            self.signature = keys.get("class") == "sig"
        if tag == "a" and keys["href"].startswith("#"):
            target = unquote(keys["href"][1:])
            self.links.append(target)
            if self.signature:
                self.edges[self.current].add(target)

    def handle_data(self, data):
        if self.in_summary and self.current:
            self.summaries[self.current].add(data)

    def handle_endtag(self, tag):
        if tag == "article":
            self.current = None
        if tag == "pre":
            self.signature = False
        if tag == "summary":
            self.in_summary = False


index = Index()
index.feed((Path(__file__).resolve().parents[1] / "site/index.html").read_text())
index.close()
broken = set(index.links) - index.ids
if broken:
    raise SystemExit(f"Broken documentation links {broken}")
prefix = "FiniteBasis.BA."
for name, children in {
    "FO.adjacentCollapse": ["Ar", "FO.PrenexInduction", "FO.BoundedInduction"],
    "FO.PrenexInduction": ["FO.Prenex", "Ind", "FO.sectionAt"],
    "FO.BoundedInduction": ["FO.Form.bounded", "Ind"],
    "FO.wilkieEquality": ["FO.FiniteBasisExists", "FO.DeltaZero", "FO.Level"],
    "FO.FiniteBasisExists": ["FO.models", "FO.BoundedInduction"],
    "FO.models": ["FO.Form.sat"],
    "FO.Level": ["FO.Prenex", "FO.Form.sat"],
    "FO.DeltaZero": ["FO.Form.bounded", "FO.Form.sat"],
}.items():
    for target in children:
        if prefix + target not in index.edges[prefix + name]:
            raise SystemExit(f"Missing signature link from {name} to {target}")
for theorem in ["adjacentCollapse", "wilkieEquality"]:
    if not {"Proof", "Lean type", "Axioms"} <= index.summaries[prefix + "FO." + theorem]:
        raise SystemExit(f"Incomplete proof display for {theorem}")
print(f"Verified {len(index.links)} internal links and the main definition paths.")

# The GitHub-native fallback must work even when Pages is unavailable.
root = Path(__file__).resolve().parents[1]
markdown = (root / "site/README.md").read_text()
if not markdown.count("### [") == markdown.count("<summary>Proof</summary>") == markdown.count("<summary>Lean type and axioms</summary>") > 0:
    raise SystemExit("Missing statements, proofs or checked types in the GitHub index")
for name in ["PrenexInduction", "BoundedInduction", "FiniteBasisExists", "DeltaZero", "Level"]:
    if f"[`{name}`](https://github.com/coharuhi/arithmetic/blob/" not in markdown:
        raise SystemExit(f"Missing GitHub definition link to {name}")
print("Verified GitHub fallback proof panels and definition links.")
