import MahloV2.SideMushroom.Abs
import MahloV2.SideMushroom.OfMahlo
import MahloV2.SideMushroom.ToMahlo
import MahloV2.WF.Main

/-! 新しい ocf-mahlo の可算な標準形全体 `MahloNF` と SideMushroom の可算な標準形全体 `MushNF` の比較。

- `toMushNF`・`ofMushNF`: 両向きの埋め込み（狭義単調な写像）。
- `sameHeight`: そこから選択公理も排中律も使わずに言えること。順序を保つ対応で、どちらの側のどの元にも
  相手がないことはないものがある。 -/

namespace SideMushroom

open MahloOCF (Tm Lt WNF)

/-- 新しい ocf-mahlo の可算な（`Ω_0` 未満の）標準形 -/
def MahloNF := {x : Tm // MahloOCF.isNF x = true ∧ MahloOCF.lt x (.Om .zero) = true}

/-- SideMushroom の可算な標準形 -/
def MushNF := {x : T // isOT x}

instance : LT MahloNF := ⟨fun x y => MahloOCF.lt x.1 y.1 = true⟩
instance : LT MushNF := ⟨fun x y => x.1 < y.1⟩

theorem MahloNF.wo : WO fun x y : MahloNF => x < y :=
  have ⟨h1, h2, h3⟩ := MahloOCF.lt_strictTotal_NF
  have e {a b : MahloNF} : a < b → MahloOCF.NFLt ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := id
  ⟨fun a => h1 ⟨a.1, a.2.1⟩, fun {a b c} h h' => h2 ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩ h h',
    fun a b => (h3 ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩).imp id (.imp (fun h => Subtype.ext (congrArg (·.1) h)) id),
    Subrelation.wf (fun h => e h) (InvImage.wf (fun a : MahloNF => (⟨a.1, a.2.1⟩ : MahloOCF.NF)) MahloOCF.wellFounded_NFLt)⟩

theorem MushNF.wo : WO fun x y : MushNF => x < y :=
  ⟨fun _ => T.irrefl _, T.trans, fun a b => (T.total a.1 b.1).imp id fun h => h.symm.imp (fun h => Subtype.ext h.symm) id,
    Subrelation.wf (fun {x _} h => ⟨x.2.nf.1, h⟩) (InvImage.wf (·.1) T.nf_wf)⟩

/-- 新しい ocf-mahlo から SideMushroom への埋め込み -/
def toMushNF (x : MahloNF) : MushNF := ⟨ofMahlo x.1, ofMahlo_isOT x.2.1⟩

/-- SideMushroom から新しい ocf-mahlo への埋め込み -/
def ofMushNF (x : MushNF) : MahloNF := ⟨toMahlo x.1, (toMahlo_wnf x.2).1, MahloOCF.lt_iff_Lt.2 (toMahlo_wnf x.2).2⟩

theorem toMushNF_lt {x y : MahloNF} (h : x < y) : toMushNF x < toMushNF y :=
  ofMahlo_lt x.2.1 y.2.1 (MahloOCF.lt_iff_Lt.1 y.2.2) (MahloOCF.lt_iff_Lt.1 h)

theorem ofMushNF_lt {x y : MushNF} (h : x < y) : ofMushNF x < ofMushNF y :=
  MahloOCF.lt_iff_Lt.2 (toMahlo_lt x.2 y.2 h)

/-- 二つの体系の高さは同じ: 順序を保つ対応 `R` で、どの元にも相手がないことはないものがある。
古典論理では `R` は順序同型になり、二つの順序型は一致する。 -/
theorem sameHeight : ∃ R : MahloNF → MushNF → Prop,
    (∀ {a a' b b'}, R a b → R a' b' → (a < a' ↔ b < b')) ∧ (∀ a, ¬¬ ∃ b, R a b) ∧ ∀ b, ¬¬ ∃ a, R a b :=
  corr MahloNF.wo MushNF.wo toMushNF_lt ofMushNF_lt

end SideMushroom

/-- info: 'SideMushroom.toMushNF_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.toMushNF_lt

/-- info: 'SideMushroom.ofMushNF_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.ofMushNF_lt

/-- info: 'SideMushroom.sameHeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.sameHeight
