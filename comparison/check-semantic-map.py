import re,sys
from pathlib import Path
m=Path(sys.argv[1])
tex=Path(sys.argv[2]).read_text()
p=Path(sys.argv[3])
want=set(re.findall(r"\\label\{([^}]+)\}",tex))
lines=m.read_text().splitlines()[1:]
if len(sys.argv)>4:
 allowed = {x.rsplit(".",1)[-1] for x in Path(sys.argv[4]).read_text().splitlines()}
else:
 allowed = {f.stem for f in p.glob("*.lean")}
got={}
all_text={}
for line in lines:
 name,refs=line.split("\t")
 assert name not in got,name
 got[name]=refs
 for ref in refs.split("; "):
  mod,thm=ref.split(":")
  assert mod in allowed,(name,mod,"not in exact replay scope")
  if mod not in all_text: all_text[mod]=(p/f"{mod}.lean").read_text()
  if not re.search(r"(?m)\b(?:theorem|lemma|def|abbrev) "+re.escape(thm)+r"(?![\w'])",all_text[mod]):
   raise ValueError((name,mod,thm,"missing declaration"))
assert want==set(got),(want-set(got),set(got)-want)
print(len(got),"TeX labels enumerated")
