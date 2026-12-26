import MahloV2.FS.Main
import MahloV2.SideMushroom.Norm

/-! 順序同型 `MahloNF ≅ MushNF` の仮組み。

`tightIso` は、基本列に沿ってぴったり進む写像 `h`（`Tight`: `h a` は `h (a[n])` のどれよりも大きい最小の元）から
順序同型を作る。使う基本列の性質は `FS` だけなので、`fs` はどの基本列に取り替えてもよい。ここでは項の構造から計算する基本列
`MahloNF.fs`（`FS/`）を使う。逆向きの埋め込みには `ofMushNF` を使う。逆写像は、`ofMushNF b` から基本列を下って探すので計算できる。

`sizeIso` は、同じ位置（`Same`: 下にある元どうしが二重否定つきで対応する）にある相手の大きさを計算できる関数で押さえられれば、
順序同型ができること。相手の候補が有限個になるので、どれが相手かは順に決められる。写像の式を正確に知る必要はない。

残っている仮定は、`Tight` を満たす `h` か、`sizeIso` の `p`・`q` のどちらか。 -/

namespace SideMushroom

/-- どの基本列についても、ぴったり進む写像から順序同型ができる -/
def tightIso {fs : MahloNF → Nat → MahloNF} (F : FS (fun x y : MahloNF => x < y) fs) {h : MahloNF → MushNF}
    (H : Tight (fun x y : MahloNF => x < y) (fun x y : MushNF => x < y) fs h) :
    Iso (fun x y : MahloNF => x < y) fun x y : MushNF => x < y :=
  H.iso MahloNF.wo MushNF.wo F ofMushNF_lt

/-- `MahloNF.fs` を使った仮組み -/
def mahloIso {h : MahloNF → MushNF} (H : Tight (fun x y : MahloNF => x < y) (fun x y : MushNF => x < y) MahloNF.fs h) :
    Iso (fun x y : MahloNF => x < y) fun x y : MushNF => x < y :=
  tightIso MahloNF.isFS H

/-- 同じ位置にある相手の大きさを、両側とも計算できる関数で押さえられれば、順序同型ができる -/
def sizeIso {p : MahloNF → Nat} {q : MushNF → Nat}
    (hp : ∀ {a b}, Same MahloNF.wo (fun x y : MushNF => x < y) a b → nmS b.1 ≤ p a)
    (hq : ∀ {a b}, Same MahloNF.wo (fun x y : MushNF => x < y) a b → nmM a.1 ≤ q b) :
    Iso (fun x y : MahloNF => x < y) fun x y : MushNF => x < y :=
  candIso MahloNF.wo MushNF.wo toMushNF_lt ofMushNF_lt (l := fun a => MushNF.nm.enum (p a)) (r := fun b => MahloNF.nm.enum (q b))
    (fun h => MushNF.nm.mem (hp h)) fun h => MahloNF.nm.mem (hq h)

end SideMushroom

/-- info: 'SideMushroom.sizeIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.sizeIso

/-- info: 'SideMushroom.mahloIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.mahloIso
