import MahloV2.FS.Mah
import MahloV2.SideMushroom.Main

/-! 近似 `ap` の仕様と、基本列 `fs` の性質 -/

namespace MahloOCF.FS

open Tm

variable {A : List (Tm × Tm) → Tm → Tm} {κ : Nat} {a b c d g l p r u v w x y z B D π ζ : Tm} {i j k n m N : Nat} {E E' : List (Tm × Tm)}

theorem filt_spec (hu : WNF u) (hE : Gd E) : Gd (filt u E) ∧ (∀ e, e ∈ filt u E → Lt e.2 u ∧ e ∈ E) ∧
    (∀ z, In E u z ↔ In (filt u E) u z) ∧ ((E = [] → Lt u (.Om .zero)) → filt u E = [] → Lt u (.Om .zero)) := by
  induction hE with
  | nil => exact ⟨.nil, nofun, fun _ => .rfl, fun h _ => h rfl⟩
  | @cons g d E h1 h2 h3 h4 h5 h6 h7 h8 h9 ih =>
    rw [filt]
    split <;> rename_i h
    · refine ⟨.cons h1 h2 h3 h4 h5 h6 h7 h8 h9, fun e he => ⟨?_, he⟩, fun _ => .rfl, nofun⟩
      obtain rfl | he := List.mem_cons.1 he
      · exact h
      · exact transY (h1.wnf e he).2 h3 hu (h7 e he).1 h
    · obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨i1, fun e he => ⟨(i2 e he).1, List.mem_cons_of_mem _ (i2 e he).2⟩, fun z => .trans ⟨fun k => ⟨k.w, k.lt, (K_cons.1 k.k).2⟩,
        fun k => ⟨k.w, k.lt, K_cons.2 ⟨inC_of_lt h3 k.w (lt_of_lt_of_leY k.w hu h3 k.lt (le_of_not_ltY h3 hu h)), k.k⟩⟩⟩ (i3 z), fun _ k => i4 ?_ k⟩
      exact fun e => lt_of_le_of_ltY hu h3 .om_zero (le_of_not_ltY h3 hu h) (h9 e)

theorem prin_pos (h : isPrincipal u = true) : u ≠ .zero := by rintro rfl; cases h

/-- `low` の仕様から、`asm` で作る近似の仕様が出る -/
theorem low_spec (hA : ∀ {E' b}, Gd E' → (∀ e, e ∈ E' → e.1 ≠ .zero) → E' ≠ [] → WNF b → b ≠ .zero → K E' b → SpA κ E' b (A E' b)) :
    ∀ {u}, WNF u → u ≠ .zero → ∀ {E}, Gd E → (∀ e, e ∈ E → e.1 ≠ .zero) → K E u → (E = [] → Lt u (.Om .zero)) →
      SpA (κ + 1) E u (asm (κ + 1) u (low A (κ + 1) u E)) := by
  intro u
  induction u with
  | zero => intro _ h; exact (h rfl).elim
  | plus a b _ ih =>
    intro hu _ E hE hpos hk h0
    exact .plus hu (K_plus.1 hk).1 (ih hu.plus.2.1 hu.plus.2.2.2 hE hpos (K_plus.1 hk).2 fun e =>
      transY hu.plus.2.1 hu .om_zero (lt_plus_rightY hu) (h0 e))
  | M j =>
    intro hu _ E hE hpos hk h0
    refine SpP.asm hE rfl ?_
    have ⟨h1, h2, h3, h4⟩ := filt_spec hu hE
    refine SpP.congr (fun z => (h3 z).symm) id ?_
    rw [low]
    generalize filt (.M j) E = E' at *
    cases E' with
    | nil => exfalso; have := lev_le_of_lt_gen (h4 h0 rfl); have := hu.M; simp only [lev] at *; omega
    | cons e E' => exact mah_spec (g := e.1) (d := e.2) ⟨hA, h1, nofun, fun e he => hpos e (h2 e he).2, fun e he => (h2 e he).1, hu, K_M, hu.M, .inl rfl⟩
  | Xi j B _ =>
    intro hu _ E hE hpos hk h0
    refine SpP.asm hE rfl ?_
    have ⟨h1, h2, h3, h4⟩ := filt_spec hu hE
    refine SpP.congr (fun z => (h3 z).symm) id ?_
    rw [low]
    generalize filt (.Xi j B) E = E' at *
    cases E' with
    | nil => exact (not_lt_zero _ ((lt_OF_omY (.inl ⟨_, _, rfl⟩) hu .zero).1 (h4 h0 rfl))).elim
    | cons e E' =>
      exact xi_spec (g := e.1) (d := e.2) ⟨hA, h1, nofun, fun e he => hpos e (h2 e he).2, fun e he => (h2 e he).1, hu,
        fun e he => hk e (h2 e he).2, hu.xi.1, .inr ⟨_, rfl⟩⟩
  | Om c ih =>
    intro hu _ E hE hpos hk h0
    refine SpP.asm hE rfl ?_
    have hc0 (e : E = []) : False := not_lt_zero _ (lt_om_iffG.1 (h0 e))
    rw [low]
    split <;> rename_i hr
    · have ⟨h1, h2, h3, h4⟩ := filt_spec hu hE
      refine SpP.congr (fun z => (h3 z).symm) id ?_
      generalize filt (.Om c) E = E' at *
      cases E' with
      | nil => exact (not_lt_zero _ (lt_om_iffG.1 (h4 h0 rfl))).elim
      | cons e E' =>
        refine om_spec (g := e.1) (d := e.2) (fun hg => hA h1 (fun e he => hpos e (h2 e he).2) nofun (h1.wnf _ List.mem_cons_self).1 hg h1.K_top)
          h1 (fun e he => (h2 e he).1) hu (fun e he => hk e (h2 e he).2) ?_
        simpa only [isRegTerm, Bool.or_eq_true, beq_iff_eq] using hr
    · simp only [isRegTerm, Bool.or_eq_true, beq_iff_eq, not_or] at hr
      exact lim_spec hE hpos (Nat.le_add_left _ _) hu hr.1 hr.2 (ih hu.om.1 hr.1 hE hpos (K_om.1 hk) fun e => (hc0 e).elim)
  | Psi π B _ _ =>
    intro hu _ E hE hpos hk h0
    refine SpP.asm hE rfl ?_
    have ⟨h1, h2, h3, h4⟩ := filt_spec hu hE
    refine SpP.congr (fun z => (h3 z).symm) id ?_
    rw [low]
    generalize filt (.Psi π B) E = E' at *
    have hP := hu.psi
    have hlt := lt_psi_targetY hu
    have hk' e (he : e ∈ E') := (inC_psi_iff.1 (hk e (h2 e he).2)).resolve_left (Lt.asymmY (h1.wnf e he).2 hu (h2 e he).1)
    have hG : Gd ((B, .Psi π B) :: E') := .cons h1 hP.aF hu hP.Ca (fun e he => (hk' e he).2.1) (fun e he => hk e (h2 e he).2)
      (fun e he => ⟨(h2 e he).1, .inr (hk' e he).2.2⟩) (.inl ⟨π, rfl⟩) (h4 h0)
    have hK : K ((B, .Psi π B) :: E') π := K_cons.2 ⟨?_, fun e he => (hk' e he).1⟩
    have hl : ∀ e, e ∈ (B, Tm.Psi π B) :: E' → Lt e.2 π := List.forall_mem_cons.2 ⟨hlt, fun e he => transY (h1.wnf e he).2 hu hP.piF (h2 e he).1 hlt⟩
    have hf : filt π ((B, .Psi π B) :: E') = (B, .Psi π B) :: E' := by rw [filt, ite_eq_left hlt]
    refine SpP.congr (E := (B, .Psi π B) :: E') (u := π) (fun z => ⟨fun h => ⟨h.w, ?_, (K_cons.1 h.k).2⟩,
      fun h => ⟨h.w, transY h.w hu hP.piF h.lt hlt, K_cons.2 ⟨inC_of_lt hu h.w h.lt, h.k⟩⟩⟩) ?_ ?_
    · exact (goodYL (wnf_list2 hu h.w)).coll_psiS (mem_subsL_self (by simp)) z (mem_subsL_self (by simp)) (K_cons.1 h.k).1 h.lt
    · obtain rfl | ⟨c, rfl, _⟩ | ⟨n, D, rfl⟩ := hP.tgt <;> first | exact id | exact fun h => by cases h
    · have ho (c : Tm) (e : π = .Om c) (hc : c = .zero ∨ isSucc c = true) : SpP (κ + 1) ((B, .Psi π B) :: E') π (low A (κ + 1) π ((B, .Psi π B) :: E')) := by
        subst e
        rw [low, ite_eq_left (by simpa only [isRegTerm, Bool.or_eq_true, beq_iff_eq] using hc), hf]
        exact om_spec (fun hB => hA hG (List.forall_mem_cons.2 ⟨hB, fun e he => hpos e (h2 e he).2⟩) nofun hP.aF hB hG.K_top) hG hl hP.piF hK hc
      obtain h | ⟨c, h, hs⟩ | ⟨n, D, rfl⟩ := hP.tgt
      · exact ho _ h (.inl rfl)
      · exact ho _ h (.inr hs)
      · rw [low, hf]
        have hB : B ≠ .zero := by rintro rfl; exact not_lt_zero _ (hP.act _ _ rfl)
        exact xi_spec ⟨hA, hG, nofun, List.forall_mem_cons.2 ⟨hB, fun e he => hpos e (h2 e he).2⟩, hl, hP.piF, hK, hP.piF.xi.1, .inr ⟨_, rfl⟩⟩
    · obtain rfl | ⟨c, rfl, hs⟩ | ⟨n, D, rfl⟩ := hP.tgt
      · rw [inC_om]; exact inC_zero _ _
      · rw [inC_om]; exact inC_of_lt hu hP.piF.om.1 (cxY hu hs)
      · have hD := hP.piF.xi.2.1
        have := hP.act _ _ rfl
        exact inC_xi_iff.2 (.inr ⟨inC_of_fr D hP.piF.xi.2.2 (fun v hv k => transY (hD.of_mem_subs hv) hD hP.aF k this)
          fun l hl => inC_of_lt hu (wnf_fr hD hl) (fr_lt hu (.inr ⟨_, rfl⟩) l hl), this⟩)

theorem okc_lt (hw : WNF w) (hu : WNF u) (h : okc w u) : Lt w u := by
  induction u with
  | zero => exact h.elim
  | plus a b _ ih =>
    obtain h | h := h
    · exact lt_of_le_of_ltY hw hu.plus.1 hu (le_of_not_ltY hu.plus.1 hw (sees_le hu.plus.1 hw h)) (lt_plus_leftY hu)
    · exact transY hw hu.plus.2.1 hu (ih hu.plus.2.1 h) (lt_plus_rightY hu)
  | _ => exact h

/-- `ap` の仕様 -/
theorem ap_spec : ∀ {k E u}, Gd E → (∀ e, e ∈ E → e.1 ≠ .zero) → WNF u → u ≠ .zero → K E u → (E = [] → Lt u (.Om .zero)) →
    SpA k E u (ap k E u)
  | 0, _, _, hE, _, hu, h0, _, _ => {
      mem := ⟨.zero, zero_lt h0, K_zero⟩, up := fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, big := .inl (Nat.zero_le _)
      fx := fun h => absurd h (Nat.not_succ_le_zero _)
      ad := fun _ hw hO H h _ => ⟨okc_lt hw hu h, fun _ hD hs _ => (sees_nm hE hw hO H hD.w hD.k hs).1⟩ }
  | _ + 1, _, _, hE, hpos, hu, h0, hk, hl =>
    low_spec (fun h1 h2 h3 h4 h5 h6 => ap_spec h1 h2 h4 h5 h6 fun e => (h3 e).elim) hu h0 hE hpos hk hl

/-! ## 基本列 -/

theorem fs_zero : ∀ {n}, fs .zero n = .zero
  | 0 => rfl
  | n + 1 => by simp only [fs, fs_zero, ap, asm, ite_self]

section
variable (ha : WNF a) (h0 : a ≠ .zero) (hc : Lt a (.Om .zero))
include ha h0 hc

theorem fs_spec (n : Nat) : In [] a (fs a n) ∧ ∀ b, WNF b → Lt b a → Lt (fs a n) b → nm a + n + 1 ≤ nm b ∧ nm (fs a n) ≤ nm b := by
  have S k : SpA k [] a (ap k [] a) := ap_spec .nil nofun ha h0 nofun fun _ => hc
  induction n with
  | zero => exact ⟨(S _).mem, fun b hb h k => (S _).up b ⟨hb, h, nofun⟩ trivial k⟩
  | succ n ih =>
    simp only [fs]; split <;> rename_i h1
    · exact ⟨(S _).mem, fun b hb h k => (S _).up b ⟨hb, h, nofun⟩ trivial k⟩
    · refine ⟨ih.1, fun b hb h k => ⟨((S _).up b ⟨hb, h, nofun⟩ trivial ?_).1, (ih.2 b hb h k).2⟩⟩
      exact lt_of_le_of_ltY (S _).mem.w ih.1.w hb (le_of_not_ltY ih.1.w (S _).mem.w h1) k

theorem fs_mono (h : m ≤ n) : Le (fs a m) (fs a n) := by
  have hw n := (fs_spec ha h0 hc n).1.w
  induction h with
  | refl => exact .inl rfl
  | step _ ih =>
    refine le_transY (hw _) (hw _) (hw _) ih ?_
    simp only [fs]; split
    · exact .inr ‹_›
    · exact .inl rfl

theorem fs_cof (hb : WNF b) (h : Lt b a) : Le b (fs a (nm b)) :=
  have S := fs_spec ha h0 hc (nm b)
  le_of_not_ltY S.1.w hb fun k => by have := (S.2 b hb h k).1; omega

theorem fs_bach (hb : WNF b) (h : Lt b a) (h' : Lt (fs a n) b) : Le (fs a n) (fs b 0) := by
  have S := fs_spec ha h0 hc n
  have T := fs_spec hb (by rintro rfl; exact not_lt_zero _ h') (transY hb ha .om_zero h hc) 0
  refine le_of_not_ltY T.1.w S.1.w fun k => ?_
  have := (T.2 _ S.1.w h' k).1
  have := (S.2 b hb h h').2
  omega

end

end MahloOCF.FS

namespace SideMushroom

open MahloOCF (Tm Lt WNF)

theorem MahloNF.ne {a b : MahloNF} (h : b < a) : a.1 ≠ .zero := fun e =>
  MahloOCF.not_lt_zero _ (e ▸ MahloOCF.lt_iff_Lt.1 h)

/-- 可算な標準形の基本列 `a[n]`（項の構造から直接計算する） -/
def MahloNF.fs (a : MahloNF) (n : Nat) : MahloNF :=
  ⟨MahloOCF.FS.fs a.1 n, by
    have h2 := MahloOCF.lt_iff_Lt.1 a.2.2
    by_cases h : a.1 = .zero
    · have : MahloOCF.FS.fs a.1 n = .zero := by rw [h, MahloOCF.FS.fs_zero]
      exact (this.trans h.symm).symm ▸ a.2
    · have ⟨h3, h4, _⟩ := (MahloOCF.FS.fs_spec a.2.1 h h2 n).1
      exact ⟨h3, MahloOCF.lt_iff_Lt.2 (MahloOCF.transY h3 a.2.1 .om_zero h4 h2)⟩⟩

theorem MahloNF.le {a b : MahloNF} (h : MahloOCF.Le a.1 b.1) : a = b ∨ a < b := h.imp Subtype.ext MahloOCF.lt_iff_Lt.2

/-- 基本列の性質: 降下・単調性・共終性・バッハマン性 -/
theorem MahloNF.isFS : FS (fun x y : MahloNF => x < y) MahloNF.fs where
  down {a _} n h := MahloOCF.lt_iff_Lt.2 (MahloOCF.FS.fs_spec a.2.1 (ne h) (MahloOCF.lt_iff_Lt.1 a.2.2) n).1.lt
  mono {a m n} h := by
    by_cases h0 : a.1 = .zero
    · refine .inl (Subtype.ext ?_)
      show MahloOCF.FS.fs a.1 m = MahloOCF.FS.fs a.1 n
      rw [h0, MahloOCF.FS.fs_zero, MahloOCF.FS.fs_zero]
    · exact le (MahloOCF.FS.fs_mono a.2.1 h0 (MahloOCF.lt_iff_Lt.1 a.2.2) h)
  cof {a b} h := ⟨_, le (MahloOCF.FS.fs_cof a.2.1 (ne h) (MahloOCF.lt_iff_Lt.1 a.2.2) b.2.1 (MahloOCF.lt_iff_Lt.1 h))⟩
  bach {a b _} h1 h2 := le (MahloOCF.FS.fs_bach a.2.1 (ne h2) (MahloOCF.lt_iff_Lt.1 a.2.2) b.2.1 (MahloOCF.lt_iff_Lt.1 h2) (MahloOCF.lt_iff_Lt.1 h1))

end SideMushroom

/-- info: 'SideMushroom.MahloNF.isFS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SideMushroom.MahloNF.isFS
