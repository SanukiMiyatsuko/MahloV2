import MahloV2.FS.Basic

/-! 最後の加数の下の近似から、和の下の近似を作る（`asm`） -/

namespace MahloOCF.FS

open Tm

variable {a b c d e g l p r u v w x y z B D π : Tm} {i j k n m : Nat} {E : List (Tm × Tm)} {P : Tm → Prop}

/-- `r` が、条件 `E` を満たす `u` 未満の項のうち `P` を満たすものの、よい近似であること -/
structure Sp (k : Nat) (E : List (Tm × Tm)) (u : Tm) (P : Tm → Prop) (r : Tm) : Prop where
  mem : In E u r
  up : ∀ z, In E u z → P z → Lt r z → k ≤ nm z ∧ nm r ≤ nm z
  big : k ≤ nm r ∨ ∀ z, In E u z → P z → ¬ Lt r z

/-- `u` が `Ω` の不動点でなければ、`u` 未満の不動点は `r` 以下 -/
def Fx (k : Nat) (E : List (Tm × Tm)) (u r : Tm) : Prop :=
  1 ≤ k → omegaFixed u = false → ∀ z, In E u z → omegaFixed z = true → ¬ Lt r z

/-- `w` 以上の同じ階の項のノルムは `w` のノルム以上 -/
def Hw (E : List (Tm × Tm)) (w : Tm) : Prop :=
  ∀ l, WNF l → K E l → isPrincipal l = true → lev l = lev w → ¬ Lt l w → nm w ≤ nm l

/-- 和でない項の近似 -/
structure SpP (k : Nat) (E : List (Tm × Tm)) (u p : Tm) : Prop extends Sp k E u (isPrincipal · = true) p where
  pr : p = .zero ∨ isPrincipal p = true
  fx : Fx k E u p

/-- すべての項の近似。`ad` は `r` に `w` が見えないときの、`w` が見える項の近似 -/
structure SpA (k : Nat) (E : List (Tm × Tm)) (u r : Tm) : Prop extends Sp k E u (fun _ => True) r where
  fx : Fx k E u r
  ad : ∀ w, WNF w → IsOF w → Hw E w → okc w u → sees w r = false →
    Lt (ad w r) u ∧ ∀ D, In E u D → sees w D = true → Lt (FS.ad w r) D → nm (FS.ad w r) ≤ nm D

/-! ### `r + w` -/

theorem ad_prin (h : isPrincipal r = true) : ad w r = if Lt r w then w else .plus r w := by
  cases r <;> first | rfl | cases h

theorem ad_spec (hw : WNF w) (pw : isPrincipal w = true) (hr : WNF r) : WNF (ad w r) ∧ Le r (ad w r) ∧
    ad w r ≠ .zero ∧ ∀ a, WNF a → Le (hd r) a → ¬ Lt a w → Le (hd (ad w r)) a := by
  have h0 : w ≠ .zero := by rintro rfl; cases pw
  have hP (r : Tm) (hr : WNF r) (pr : isPrincipal r = true) : WNF (ad w r) ∧ Le r (ad w r) ∧
      ad w r ≠ .zero ∧ ∀ a, WNF a → Le (hd r) a → ¬ Lt a w → Le (hd (ad w r)) a := by
    rw [ad_prin pr]
    split <;> rename_i h
    · exact ⟨hw, .inr h, h0, fun a ha _ h => by rw [hd_prin pw]; exact le_of_not_ltY ha hw h⟩
    · have := mk_plus hr hw pr h0 (by rw [hd_prin pw]; exact le_of_not_ltY hr hw h)
      exact ⟨this, .inr (lt_plus_leftY this), nofun, fun a _ h _ => by rwa [hd_prin pr] at h⟩
  induction r with
  | zero => exact ⟨hw, .inr (zero_lt h0), h0, fun a ha _ h => by rw [ad, hd_prin pw]; exact le_of_not_ltY ha hw h⟩
  | plus c b _ ih =>
    have ⟨hc, hb, pc, hb0⟩ := hr.plus
    have ⟨h1, h2, h3, h4⟩ := ih hb
    rw [ad]
    split <;> rename_i h
    · exact ⟨hw, .inr ((lt_plus_prin_iffY hr pw).2 h), h0, fun a ha _ h => by rw [hd_prin pw]; exact le_of_not_ltY ha hw h⟩
    · exact ⟨mk_plus hc h1 pc h3 (h4 c hc (plus_hd hr) h), h2.imp (congrArg _) lt_plus_plus_same.2, nofun, fun _ _ h _ => h⟩
  | _ => exact hP _ hr rfl

theorem ad_inC (h : inC r g d = true) (h' : inC w g d = true) : inC (ad w r) g d = true := by
  have hP (r : Tm) (h : inC r g d = true) (pr : isPrincipal r = true) : inC (ad w r) g d = true := by
    rw [ad_prin pr]
    split
    · exact h'
    · rw [inC_plus, h, h']; rfl
  induction r with
  | zero => exact h'
  | plus c b _ ih =>
    rw [inC_plus, Bool.and_eq_true] at h
    rw [ad]
    split
    · exact h'
    · rw [inC_plus, h.1, ih h.2]; rfl
  | _ => exact hP _ h rfl

theorem ad_sees (hw : WNF w) (hO : IsOF w) (hr : WNF r) : sees w (ad w r) = true := by
  have hs := sees_self hw hO
  have hP (r : Tm) (hr : WNF r) (pr : isPrincipal r = true) : sees w (ad w r) = true := by
    have := (ad_spec hw hO.principal hr).1
    rw [ad_prin pr] at this ⊢
    split
    · exact hs
    · rw [ite_eq_right ‹_›] at this; exact (sees_plus this hw).2 (.inr hs)
  induction r with
  | zero => exact hs
  | plus c b _ ih =>
    have := (ad_spec hw hO.principal hr).1
    rw [ad] at this ⊢
    split
    · exact hs
    · rw [ite_eq_right ‹_›] at this; exact (sees_plus this hw).2 (.inr (ih hr.plus.2.1))
  | _ => exact hP _ hr rfl

/-! ### `p + p + ⋯` -/

theorem rep_spec (hp : WNF p) (pp : isPrincipal p = true) : ∀ {n}, WNF (rep p n) ∧ hd (rep p n) = p ∧ rep p n ≠ .zero ∧
    nm (rep p n) = nm p + n
  | 0 => ⟨hp, hd_prin pp, fun e => (by rw [show p = .zero from e] at pp; cases pp), rfl⟩
  | n + 1 => by
    have ⟨h1, h2, h3, h4⟩ := rep_spec hp pp (n := n)
    exact ⟨mk_plus hp h1 pp h3 (.inl h2), rfl, nofun, by simp only [rep, nm, h4]; omega⟩

theorem rep_K (h : K E p) : ∀ {n}, K E (rep p n)
  | 0 => h
  | _ + 1 => K_plus.2 ⟨h, rep_K h⟩

theorem rep_sees (hp : WNF p) (pp : isPrincipal p = true) (hw : WNF w) (h : sees w p = true) : ∀ {n}, sees w (rep p n) = true
  | 0 => h
  | n + 1 => (sees_plus (rep_spec hp pp (n := n + 1)).1 hw).2 (.inl h)

theorem rep_lt (hp : WNF p) (pp : isPrincipal p = true) : ∀ {n D}, WNF D → Lt (rep p n) D → Le (hd D) p →
    ∃ D', WNF D' ∧ D' ≠ .zero ∧ nm p + n ≤ nm D ∧ nm D' + n + 1 ≤ nm D ∧ (K E D → K E D') ∧
      ∀ w, WNF w → sees w D = true → sees w p = false → sees w D' = true := by
  have hs {n : Nat} {D : Tm} (hD : WNF D) (h : Lt (rep p n) D) (h' : Le (hd D) p) : ∃ D', D = .plus p D' := by
    have ⟨h1, h2, h3, _⟩ := rep_spec hp pp (n := n)
    have hl : Le p (rep p n) := by have := hd_le h1; rwa [h2] at this
    cases e : isPrincipal D with
    | true => exact (not_lt_of_leY hp h1 hl (lt_of_lt_of_leY h1 hD hp h (by rwa [hd_prin e] at h'))).elim
    | false =>
      obtain rfl | ⟨a, D', rfl⟩ := not_prin e
      · exact (not_lt_zero _ h).elim
      · obtain h' | h' := h'
        · exact ⟨D', by rw [show a = p from h']⟩
        · exact (not_lt_of_leY hp h1 hl (transY h1 hD hp h ((lt_plus_prin_iffY hD pp).2 h'))).elim
  intro n
  induction n with
  | zero =>
    intro D hD h h'
    obtain ⟨D', rfl⟩ := hs hD h h'
    exact ⟨D', hD.plus.2.1, hD.plus.2.2.2, by simp only [nm]; omega, by simp only [nm]; omega, fun h => (K_plus.1 h).2,
      fun w hw k k' => ((sees_plus hD hw).1 k).resolve_left (by rw [k']; nofun)⟩
  | succ n ih =>
    intro D hD h h'
    obtain ⟨D', rfl⟩ := hs hD h h'
    obtain ⟨D₂, h1, h2, h3, h4, h5, h6⟩ := ih hD.plus.2.1 (lt_plus_plus_same.1 h) (plus_hd hD)
    exact ⟨D₂, h1, h2, by simp only [nm]; omega, by simp only [nm]; omega, fun h => h5 (K_plus.1 h).2,
      fun w hw k k' => h6 w hw (((sees_plus hD hw).1 k).resolve_left (by rw [k']; nofun)) k'⟩

/-! ### 見える `w` のノルム -/

theorem K_leaf (hE : Gd E) (hD : WNF D) (hj : 1 ≤ j) (h : K E D) (hl : l ∈ fr (.M j) D) (hl' : lev l = j) : K E l := fun e he => by
  have hd := (hE.wnf e he).2
  by_cases k : lev e.2 ≤ j
  · refine fr_of_inC D (fun v hv h1 h2 => h1 ?_) (h e he) l hl
    exact (lt_M_iffY (hD.of_mem_subs hv) hj).2 (Nat.le_trans (lev_le_of_lt_gen h2) k)
  · exact inC_of_lt hd (wnf_fr hD hl) (lt_of_lev_lt' (by omega))

theorem prin_leaf {R : Tm} (hl : l ∈ fr R D) : isPrincipal l = true := by
  obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := fr_node hl <;> rfl

theorem sees_nm (hE : Gd E) (hw : WNF w) (hO : IsOF w) (H : Hw E w) (hD : WNF D) (h : K E D) (hs : sees w D = true) :
    nm w ≤ nm D ∧ (isPrincipal D = true → lev w < lev D → nm w + 1 ≤ nm D) := by
  obtain ⟨l, h1, h2, h3⟩ := (sees_iff hD hw hO.ne_zero).1 hs
  have h4 := H l (wnf_fr hD h1) (K_leaf hE hD (hO.lev_pos hw) h h1 h2) (prin_leaf h1) h2 h3
  refine ⟨Nat.le_trans h4 (nm_subs (fr_spec h1).1), fun pD hl => Nat.le_trans (Nat.succ_le_succ h4) (nm_fr hD pD h1 fun k => ?_)⟩
  exact Nat.not_le_of_lt hl ((lt_M_iffY hD (hO.lev_pos hw)).1 k)

/-- 同じ階の `w` 以上の項には `w` が見える -/
theorem sees_of_ge (hw : WNF w) (hO : IsOF w) (hD : WNF D) (h : ¬ Lt D w) (hl : lev D = lev w) : sees w D = true := by
  have h1 := hO.lev_pos hw
  have hM {D : Tm} (hD : WNF D) (hl : lev D = lev w) := (lt_M_iffY hD h1).2 (Nat.le_of_eq hl)
  induction D with
  | zero => rw [← hl] at h1; cases h1
  | M m => exact (h (bot_ltY rfl (Nat.le_of_eq hl) hO.principal (by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hO <;> rfl) hw)).elim
  | plus a b ih => exact (sees_plus hD hw).2 (.inl (ih hD.plus.1 (fun k => h ((lt_plus_prin_iffY hD hO.principal).2 k)) hl))
  | Om a ih =>
    have h2 : ¬ Lt a w := fun k => h ((lt_om_OFG hO hw).2 k)
    have h3 := fun k => h2 (lt_of_lev_lt' k)
    simp only [lev] at hl
    exact (sees_iff hD hw hO.ne_zero).2 ((sees_iff hD.om.1 hw hO.ne_zero).1 (ih hD.om.1 h2 (by
      have := Nat.le_of_not_lt h3; clear h3 h2 ih; omega)))
  | Xi n a => exact (sees_iff hD hw hO.ne_zero).2 ⟨_, fr_mem_xi_self (hM hD hl), hl, h⟩
  | Psi π a => exact (sees_iff hD hw hO.ne_zero).2 ⟨_, fr_mem_psi_self (hM hD hl), hl, h⟩

/-- 見えない項が `w` 以上なら、階が大きい -/
theorem lev_of_not_sees (hw : WNF w) (hO : IsOF w) (hD : WNF D) (h : ¬ Lt D w) (hs : sees w D = false) : lev w < lev D :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun k => h (lt_of_lev_lt' k)) fun hl => by
    rw [sees_of_ge hw hO hD h hl.symm] at hs; cases hs

/-! ### `asm` -/

theorem asm_prin (h : isPrincipal u = true) : asm k u p = if p = .zero then .zero else rep p (k - nm p) := by
  cases u <;> first | rfl | cases h

theorem SpP.asm (hE : Gd E) (pu : isPrincipal u = true) (h : SpP k E u p) : SpA k E u (asm k u p) := by
  rw [asm_prin pu]
  obtain h0 | pp := h.pr
  · rw [ite_eq_left h0]
    subst h0
    have hb : k = 0 ∨ ∀ z, In E u z → ¬ Lt .zero z := (Nat.eq_zero_or_pos k).imp id fun h0 z hz k' =>
      h.big.elim (fun k => absurd h0 (Nat.not_lt_of_le k)) fun k => k _ (hz.hd pu)
        (prin_hd hz.w fun e => by rw [e] at k'; exact Lt.irrefl _ k') (zero_lt fun e => by
          have := prin_hd hz.w fun e => by rw [e] at k'; exact Lt.irrefl _ k'
          rw [e] at this; cases this)
    refine {
      mem := h.mem, up := fun z hz _ k' => ⟨hb.elim (· ▸ Nat.zero_le _) (fun h => (h z hz k').elim), Nat.zero_le _⟩,
      big := hb.imp Nat.le_of_eq (fun h z hz _ => h z hz), fx := h.fx, ad := fun w hw hO H hc _ => ⟨(okc_prin pu).1 hc, ?_⟩ }
    exact fun D hD hs _ => (sees_nm hE hw hO H hD.w hD.k hs).1
  · have hp := h.mem.w
    have p0 : p ≠ .zero := by rintro rfl; cases pp
    rw [ite_eq_right p0]
    have ⟨h1, h2, h3, h4⟩ := rep_spec hp pp (n := k - nm p)
    have hr : Lt (rep p (k - nm p)) u := (hd_lt' h1 pu).1 (h2.symm ▸ h.mem.lt)
    have hpr : Le p (rep p (k - nm p)) := by have := hd_le h1; rwa [h2] at this
    have hb : k ≤ nm (rep p (k - nm p)) := by rw [h4]; omega
    -- `r` より大きい項は、先頭が `p` より大きいか、`p` の並びで始まる
    have key {z : Tm} (hz : In E u z) (k' : Lt (rep p (k - nm p)) z) : (k ≤ nm p ∧ nm p ≤ nm (hd z) ∧ Lt p (hd z)) ∨ Le (hd z) p := by
      by_cases k2 : Lt p (hd z)
      · have pz := prin_hd hz.w fun e => by rw [e] at k'; exact not_lt_zero _ k'
        exact .inl ⟨h.big.resolve_right fun hh => hh _ (hz.hd pu) pz k2, (h.up _ (hz.hd pu) pz k2).2, k2⟩
      · exact .inr (le_of_not_ltY hp (wnf_hd hz.w) k2)
    refine { mem := ⟨h1, hr, rep_K h.mem.k⟩, up := fun z hz _ k' => ?_, big := .inl hb, fx := fun h0 h0' z hz hf k' => ?_, ad := ?_ }
    · obtain ⟨k1, k2, _⟩ | k1 := key hz k'
      · have := nm_hd (x := z); rw [h4]; exact ⟨by omega, by omega⟩
      · obtain ⟨_, _, _, h5, _⟩ := rep_lt (E := E) hp pp hz.w k' k1
        rw [h4]; exact ⟨by omega, by omega⟩
    · exact h.fx h0 h0' z hz hf (lt_of_le_of_ltY hp h1 hz.w hpr k')
    · intro w hw hO H hc hs
      have hw' := (okc_prin pu).1 hc
      have ⟨a1, a2, a3, a4⟩ := ad_spec hw hO.principal h1
      by_cases k1 : Lt p w
      · have e : FS.ad w (rep p (k - nm p)) = w := by
          cases k - nm p with
          | zero => rw [rep, ad_prin pp, ite_eq_left k1]
          | succ n => rw [rep, ad.eq_2, ite_eq_left k1]
        rw [e]
        exact ⟨hw', fun D hD hs _ => (sees_nm hE hw hO H hD.w hD.k hs).1⟩
      · have hsp : sees w p = false := (Bool.not_eq_true _).mp fun k => by rw [rep_sees hp pp hw k] at hs; cases hs
        have hl := lev_of_not_sees hw hO hp k1 hsp
        have e : hd (FS.ad w (rep p (k - nm p))) = p := by
          have h5 := a4 p hp (.inl h2) k1
          refine le_antisymmY (wnf_hd a1) hp h5 ?_
          refine le_of_not_ltY (wnf_hd a1) hp fun k => ?_
          have := (hd_lt' a1 pp).1 k
          exact not_lt_of_leY hp a1 (le_transY hp h1 a1 hpr a2) this
        have hn : ∀ n, nm (FS.ad w (rep p n)) ≤ max (nm p + n) (nm w + n + 1) := by
          intro n
          induction n with
          | zero => rw [rep, ad_prin pp, ite_eq_right k1]; simp only [nm]; omega
          | succ n ih => rw [rep, ad.eq_2, ite_eq_right k1]; simp only [nm]; omega
        refine ⟨(hd_lt' a1 pu).1 (e.symm ▸ h.mem.lt), fun D hD hs' k2 => Nat.le_trans (hn _) ?_⟩
        have hr' := lt_of_le_of_ltY h1 a1 hD.w a2 k2
        obtain ⟨k3, k4, k5⟩ | k3 := key hD hr'
        · have h6 := nm_hd (x := D)
          have h7 : nm w + 1 ≤ nm D := by
            have pD := prin_hd hD.w fun e => by rw [e] at hr'; exact not_lt_zero _ hr'
            cases eD : isPrincipal D with
            | true =>
              rw [hd_prin eD] at k5
              exact (sees_nm hE hw hO H hD.w hD.k hs').2 eD (Nat.lt_of_lt_of_le hl (lev_le_of_lt_gen k5))
            | false =>
              obtain rfl | ⟨a, D', rfl⟩ := not_prin eD
              · exact (not_lt_zero _ hr').elim
              · obtain h8 | h8 := (sees_plus hD.w hw).1 hs'
                · have := (sees_nm hE hw hO H hD.w.plus.1 (K_plus.1 hD.k).1 h8).2 hD.w.plus.2.2.1
                    (Nat.lt_of_lt_of_le hl (lev_le_of_lt_gen k5))
                  simp only [nm]; omega
                · have := (sees_nm hE hw hO H hD.w.plus.2.1 (K_plus.1 hD.k).2 h8).1
                  simp only [nm]; omega
          omega
        · obtain ⟨D', h5, _, h6, h7, h8, h9⟩ := rep_lt hp pp hD.w hr' k3
          have := (sees_nm hE hw hO H h5 (h8 hD.k) (h9 w hw hs' hsp)).1
          omega

theorem hd_mono (hx : WNF x) (hy : WNF y) (h : Lt x y) : Le (hd x) (hd y) :=
  le_of_not_ltY (wnf_hd hy) (wnf_hd hx) fun k => by
    have h0 : x ≠ .zero := by rintro rfl; exact not_lt_zero _ k
    exact Lt.asymmY hx hy h (lt_of_lt_of_leY hy (wnf_hd hx) hx ((hd_lt' hy (prin_hd hx h0)).1 k) (hd_le hx))

theorem SpA.plus (hu : WNF (.plus a b)) (hK : K E a) (h : SpA k E b r) : SpA k E (.plus a b) (pl a r) := by
  have ⟨ha, hb, pa, hb0⟩ := hu.plus
  have hr := h.mem.w
  have hh : Le (hd r) a := le_transY (wnf_hd hr) (wnf_hd hb) ha (hd_mono hr hb h.mem.lt) (plus_hd hu)
  have a0 : a ≠ .zero := by rintro rfl; cases pa
  have h1 : WNF (pl a r) ∧ Lt (pl a r) (.plus a b) ∧ K E (pl a r) := by
    unfold pl; split <;> rename_i h0
    · exact ⟨ha, lt_plus_leftY hu, hK⟩
    · exact ⟨mk_plus ha hr pa h0 hh, lt_plus_plus_same.2 h.mem.lt, K_plus.2 ⟨hK, h.mem.k⟩⟩
  have h2 : nm (pl a r) = max (nm a) (if r = .zero then 0 else nm r + 1) := by
    unfold pl; split
    · exact (Nat.max_eq_left (Nat.zero_le _)).symm
    · rfl
  -- `pl a r` より大きい項は `a + z'`（`z' > r`）
  have key {z : Tm} (hz : In E (.plus a b) z) (k' : Lt (pl a r) z) : ∃ z', z = .plus a z' ∧ In E b z' ∧ Lt r z' := by
    have ha' : ¬ Lt z a := fun k => by
      refine not_lt_of_leY ha h1.1 ?_ (transY h1.1 hz.w ha k' k)
      unfold pl; split
      · exact .inl rfl
      · exact .inr (lt_plus_leftY (by have := h1.1; rwa [pl, ite_eq_right ‹_›] at this))
    obtain rfl | ⟨z', rfl, h3⟩ := btw hu hz.w hz.lt ha'
    · refine (not_lt_of_leY hz.w h1.1 ?_ k').elim
      unfold pl; split
      · exact .inl rfl
      · exact .inr (lt_plus_leftY (by have := h1.1; rwa [pl, ite_eq_right ‹_›] at this))
    · refine ⟨z', rfl, ⟨hz.w.plus.2.1, h3, (K_plus.1 hz.k).2⟩, ?_⟩
      unfold pl at k'; split at k'
      · rename_i e; rw [e]; exact zero_lt hz.w.plus.2.2.2
      · exact lt_plus_plus_same.1 k'
  refine { mem := ⟨h1.1, h1.2.1, h1.2.2⟩, up := fun z hz _ k' => ?_, big := ?_, fx := fun _ _ z hz hf k' => ?_, ad := fun w hw hO H hc hs => ?_ }
  · obtain ⟨z', rfl, h3, h4⟩ := key hz k'
    have := h.up z' h3 trivial h4
    rw [h2]; simp only [nm]
    split <;> exact ⟨by omega, by omega⟩
  · refine h.big.imp (fun h => ?_) fun h z hz _ k' => ?_
    · rw [h2]; split
      · rename_i e; rw [e] at h; exact Nat.le_trans h (Nat.zero_le _)
      · omega
    · obtain ⟨z', rfl, h3, h4⟩ := key hz k'
      exact h z' h3 trivial h4
  · obtain ⟨z', rfl, _⟩ := key hz k'
    cases hf
  · have hs' : sees w a = false ∧ sees w r = false := by
      unfold pl at hs; split at hs <;> rename_i h0
      · exact ⟨hs, by rw [h0]; exact (Bool.not_eq_true _).mp fun k => sees_le .zero hw k (zero_lt hO.ne_zero)⟩
      · have hW : WNF (.plus a r) := mk_plus ha hr pa h0 hh
        exact ⟨(Bool.not_eq_true _).mp fun k => (by rw [(sees_plus hW hw).2 (.inl k)] at hs; cases hs),
          (Bool.not_eq_true _).mp fun k => by rw [(sees_plus hW hw).2 (.inr k)] at hs; cases hs⟩
    have ⟨h3, h4⟩ := h.ad w hw hO H (hc.resolve_left (by rw [hs'.1]; nofun)) hs'.2
    have ⟨a1, a2, a3, _⟩ := ad_spec hw hO.principal hr
    have haw : ¬ Lt a w := fun k => by
      -- `w ≤ r + w < b`
      have h5 : Le w (FS.ad w r) := le_of_not_ltY a1 hw (sees_le a1 hw (ad_sees hw hO hr))
      have h6 := lt_of_le_of_ltY hw a1 hb h5 h3
      have h7 := hd_mono hw hb h6
      rw [hd_prin hO.principal] at h7
      exact not_lt_of_leY hw ha (le_transY hw (wnf_hd hb) ha h7 (plus_hd hu)) k
    have e : FS.ad w (pl a r) = .plus a (FS.ad w r) := by
      unfold pl; split <;> rename_i h0
      · rw [h0, ad_prin pa, ite_eq_right haw]; rfl
      · rw [ad.eq_2, ite_eq_right haw]
    rw [e]
    refine ⟨lt_plus_plus_same.2 h3, fun D hD hs' k' => ?_⟩
    have a5 : Lt (pl a r) D := by
      refine lt_of_le_of_ltY h1.1 (e ▸ (ad_spec hw hO.principal h1.1).1) hD.w ?_ k'
      exact e ▸ (ad_spec hw hO.principal h1.1).2.1
    obtain ⟨D', rfl, h5, _⟩ := key hD a5
    have := h4 D' h5 (((sees_plus hD.w hw).1 hs').resolve_left (by rw [‹sees w a = false ∧ _›.1]; nofun)) (lt_plus_plus_same.1 k')
    simp only [nm]; omega

end MahloOCF.FS
