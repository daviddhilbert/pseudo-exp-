module

public import PseudoExpSection4.Lemma419

/-!
# `𝕃U` as an `RV`-pullback; Lemma 4.14

A point of `𝕃U = ∐_i 𝕃_i(U_i)` in the piece `i` is `(t, x, 0, i)` with `t ∈ (1 + 𝔪)^i` and
`x ∈ U_i ⊆ K^m`. Its `lg`-fiber in `𝕃U` is `(1 + 𝔪)^i × {(x, 0, i)}`: the coordinates frozen are all
but the first `i` (`mem_frozen_liftG`). So `𝕃U` is an `RV`-pullback (`isRVPullback_liftG`) whose
graded `lg`-data has the class of `U` (`Hyp4K.gcls_pullbackG_liftG`): in degree `i` the codes are
the image of `U_i` under an injective `S`-definable map.

With Lemma 4.14 for `RV`-pullbacks (`Hyp4K.cbstar_chain`) this gives Lemma 4.14 as stated: for a
special bijection `T` on `𝕃U`, `U_T` has the class of a blowup of `U` (`Hyp4K.lemma_4_14`, which
takes the definability of `T(𝕃U)` as an argument; `Hyp4K.lemma_4_14'` derives it from the validity
of `T`).
-/

@[expose] public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial SignedValuedData

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem isRVPullback_of_hull {N : ℕ} {A : Set (Fin N → M)}
    (h : ∀ x ∈ A, D.hullPolydisc A x ⊆ A) : D.IsRVPullback A := by
  intro x hx
  refine ⟨D.frozen A (D.lgv x), Set.ext fun y => ⟨fun hy => ⟨hy.2, fun i hi => hi y hy.1 hy.2⟩,
    fun hy => ⟨h x hx hy, hy.1⟩⟩⟩

theorem lg_of_mem_K' {x : M} (hx : x ∈ D.K) : D.lg x = x :=
  D.lg_of_mem_KΔ (D.K_subset_KΔ hx)

section Lift

variable (hS : TKClosed D S) {n : ℕ} (U : D.GObj S n)

/-- The position of the tag in `𝕃U`. -/
abbrev tagPos : ℕ := maxArity fun i : Fin (n + 1) => (liftOne hS i (U.part i)).m

theorem mem_liftG {p : Fin (tagPos hS U + 1) → M} :
    p ∈ (liftG hS U).carrier ↔ ∃ i : Fin (n + 1), ∃ z ∈ (liftOne hS i (U.part i)).carrier,
      tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z = p := by
  constructor
  · intro h
    obtain ⟨i, z, hz, e⟩ := Set.mem_iUnion.mp h
    exact ⟨i, z, hz, e⟩
  · rintro ⟨i, z, hz, e⟩
    exact Set.mem_iUnion.mpr ⟨i, z, hz, e⟩

variable {hS U}

theorem liftOne_m_le (i : Fin (n + 1)) : (liftOne hS i (U.part i)).m ≤ tagPos hS U :=
  le_maxArity (fun i : Fin (n + 1) => (liftOne hS i (U.part i)).m) i

theorem liftOne_m (i : Fin (n + 1)) : (liftOne hS i (U.part i)).m = (i : ℕ) + (U.part i).m := rfl

theorem tag_low {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) (k : Fin (tagPos hS U + 1)) (hk : k.val < i) :
    D.OneAddM (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z k) := by
  have hm : k.val < (liftOne hS i (U.part i)).m := by rw [liftOne_m]; omega
  simp only [tagEmb, dif_pos hm]
  exact hz.1 ⟨k, hk⟩

theorem tag_high_K {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) (k : Fin (tagPos hS U + 1))
    (hk : (i : ℕ) ≤ k.val) :
    tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z k ∈ D.K := by
  unfold tagEmb
  split_ifs with h1 h2
  · have h1' : k.val < (i : ℕ) + (U.part i).m := h1
    have e : (⟨k, h1⟩ : Fin (liftOne hS i (U.part i)).m) =
        Fin.natAdd (i : ℕ) (⟨k - i, by omega⟩ : Fin (U.part i).m) := Fin.ext (by simp; omega)
    rw [e]
    exact (U.part i).subK _ hz.2 _
  · exact natCast_mem D.K _
  · exact D.K.zero_mem

theorem lg_tag_low {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) (k : Fin (tagPos hS U + 1)) (hk : k.val < i) :
    D.lg (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z k) = 1 :=
  D.toSignedValuedData.lg_eq_one_of (tag_low hz k hk)

theorem piece_eq {i j : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    {z' : Fin (liftOne hS j (U.part j)).m → M}
    (h : D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z) =
      D.lgv (tagEmb (A := tagPos hS U) (liftOne hS j (U.part j)).m j z')) : i = j := by
  have := congrFun h (Fin.last _)
  simp only [lgv, tagEmb_last (liftOne_m_le i), tagEmb_last (liftOne_m_le j)] at this
  rw [lg_of_mem_K' (natCast_mem D.K _), lg_of_mem_K' (natCast_mem D.K _)] at this
  exact Fin.ext (Nat.cast_injective this)

theorem mem_frozen_liftG {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) (k : Fin (tagPos hS U + 1)) :
    k ∈ D.frozen (liftG hS U).carrier
        (D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z)) ↔
      (i : ℕ) ≤ k.val := by
  constructor
  · intro hk
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu, hu1⟩ := D.toSignedValuedData.exists_oneAdd_ne_one
    have hkm : k.val < (liftOne hS i (U.part i)).m := by rw [liftOne_m]; omega
    set z' := Function.update z ⟨k, hkm⟩ u
    have hz' : z' ∈ (liftOne hS i (U.part i)).carrier := by
      refine ⟨fun k' => ?_, ?_⟩
      · by_cases e : (Fin.castAdd (U.part i).m k' : Fin (liftOne hS i (U.part i)).m) = ⟨k, hkm⟩
        · have h' : z' (Fin.castAdd (U.part i).m k') = u := by
            rw [e]; exact Function.update_self _ _ _
          rw [h']; exact hu
        · rw [show z' (Fin.castAdd (U.part i).m k') = z (Fin.castAdd (U.part i).m k') from
            Function.update_of_ne e _ _]
          exact hz.1 k'
      · have : (fun j => z' (Fin.natAdd (i : ℕ) j)) = fun j => z (Fin.natAdd (i : ℕ) j) := by
          funext j
          refine Function.update_of_ne ?_ _ _
          intro e; have := congrArg Fin.val e; simp at this; omega
        show (fun j => z' (Fin.natAdd (i : ℕ) j)) ∈ (U.part i).carrier
        rw [this]; exact hz.2
    have hlv : D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z') =
        D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z) := by
      funext k'
      by_cases e : k' = k
      · subst e
        exact (lg_tag_low hz' k' hlt).trans (lg_tag_low hz k' hlt).symm
      · simp only [lgv, tagEmb]
        split_ifs with h
        · have hne : (⟨k', h⟩ : Fin (liftOne hS i (U.part i)).m) ≠ ⟨k, hkm⟩ := fun e' =>
            e (Fin.ext (by simpa using congrArg Fin.val e'))
          rw [show z' ⟨k', h⟩ = z ⟨k', h⟩ from Function.update_of_ne hne _ _]
        · rfl
        · rfl
    have hy := hk _ ((mem_liftG hS U).mpr ⟨i, z', hz', rfl⟩) hlv
    have h1 : tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z' k = u := by
      simp [tagEmb, hkm, z']
    have h2 : D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z) k = 1 :=
      lg_tag_low hz k hlt
    rw [h1] at hy
    exact hu1 (hy.trans h2)
  · intro hk y hy hl
    obtain ⟨j, z', hz', rfl⟩ := (mem_liftG hS U).mp hy
    obtain rfl := piece_eq hl
    rw [← lg_of_mem_K' (tag_high_K hz' k hk)]
    exact congrFun hl k

theorem isRVPullback_liftG : D.IsRVPullback (liftG hS U).carrier := by
  refine isRVPullback_of_hull fun p hp y hy => ?_
  obtain ⟨i, z, hz, rfl⟩ := (mem_liftG hS U).mp hp
  obtain ⟨hl, hfr⟩ := hy
  have hle := liftOne_m_le (hS := hS) (U := U) i
  have hLm : (liftG hS U).m = tagPos hS U + 1 := rfl
  have hm := liftOne_m (hS := hS) (U := U) i
  have hle' : (liftOne hS i (U.part i)).m < (liftG hS U).m := Nat.lt_succ_of_le hle
  have hhigh : ∀ k : Fin (tagPos hS U + 1), (i : ℕ) ≤ k.val →
      y k = tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z k := fun k hk => by
    rw [hfr k ((mem_frozen_liftG hz k).mpr hk)]
    exact lg_of_mem_K' (tag_high_K hz k hk)
  refine (mem_liftG hS U).mpr ⟨i, fun k => y ⟨k, by have := k.2; omega⟩, ⟨fun k => ?_, ?_⟩, ?_⟩
  · have hk' := (Fin.castAdd (U.part i).m k).2
    have hk : (⟨(Fin.castAdd (U.part i).m k : ℕ), by omega⟩ : Fin (tagPos hS U + 1)).val <
        (i : ℕ) := by simp
    have h1 : D.lg (y ⟨(Fin.castAdd (U.part i).m k : ℕ), by omega⟩) = 1 :=
      (congrFun hl _).trans (lg_tag_low hz _ hk)
    have := (D.lg_eq_lg_iff one_ne_zero).mp (h1.trans D.lg_one.symm)
    rwa [D.vv_one, abs_one] at this
  · have e : (fun j => (fun k : Fin (liftOne hS i (U.part i)).m => y ⟨k, by have := k.2; omega⟩)
        (Fin.natAdd (i : ℕ) j)) = fun j => z (Fin.natAdd (i : ℕ) j) := by
      funext j
      have hj : (i : ℕ) ≤ (⟨(Fin.natAdd (i : ℕ) j : ℕ), by
          have := (Fin.natAdd (i : ℕ) j).2; omega⟩ : Fin (tagPos hS U + 1)).val := by simp
      have hm : (Fin.natAdd (i : ℕ) j : ℕ) < (liftOne hS i (U.part i)).m := (Fin.natAdd _ j).2
      beta_reduce
      refine (hhigh _ hj).trans ?_
      simp only [tagEmb, dif_pos hm]
      rfl
    show (fun j => (fun k : Fin (liftOne hS i (U.part i)).m => y ⟨k, by have := k.2; omega⟩)
      (Fin.natAdd (i : ℕ) j)) ∈ (U.part i).carrier
    rw [e]; exact hz.2
  · funext k
    by_cases hkm : k.val < (liftOne hS i (U.part i)).m
    · simp only [tagEmb, dif_pos hkm]; rfl
    · have hk : (i : ℕ) ≤ k.val := by rw [liftOne_m] at hkm; omega
      rw [hhigh k hk]
      simp [tagEmb, hkm]

theorem compl_frozenFS_liftG {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) :
    (frozenFS D (liftG hS U).carrier
        (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z))ᶜ =
      Finset.univ.filter fun k : Fin (liftG hS U).m => k.val < i := by
  ext k
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (mem_frozenFS.mpr ((mem_frozen_liftG hz k).mpr h'))
  · intro h h'
    have := (mem_frozen_liftG hz k).mp (mem_frozenFS.mp h')
    omega

theorem card_compl_frozenFS_liftG {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) :
    (frozenFS D (liftG hS U).carrier
        (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z))ᶜ.card = i := by
  rw [compl_frozenFS_liftG hz]
  have h := Fin.card_filter_val_lt (n := (liftG hS U).m) (m := (i : ℕ))
  have := liftOne_m_le (hS := hS) (U := U) i
  have hLm : (liftG hS U).m = tagPos hS U + 1 := rfl
  rw [liftOne_m] at this
  rw [show min (liftG hS U).m (i : ℕ) = i by omega] at h
  exact h

theorem frozenFS_liftG {i : Fin (n + 1)} {z : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) :
    frozenFS D (liftG hS U).carrier
        (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z) =
      Finset.univ.filter fun k : Fin (liftG hS U).m => (i : ℕ) ≤ k.val := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (mem_frozen_liftG hz k).mp (mem_frozenFS.mp h),
    fun h => mem_frozenFS.mpr ((mem_frozen_liftG hz k).mpr h)⟩

theorem tag_high_eq {i : Fin (n + 1)} {z z' : Fin (liftOne hS i (U.part i)).m → M}
    (h : ∀ j, z (Fin.natAdd (i : ℕ) j) = z' (Fin.natAdd (i : ℕ) j)) (k : Fin (tagPos hS U + 1))
    (hk : (i : ℕ) ≤ k.val) :
    tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z k =
      tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z' k := by
  unfold tagEmb
  split_ifs with h1
  · have h1' : k.val < (i : ℕ) + (U.part i).m := h1
    have e : (⟨k, h1⟩ : Fin (liftOne hS i (U.part i)).m) =
        Fin.natAdd (i : ℕ) (⟨k - i, by omega⟩ : Fin (U.part i).m) := Fin.ext (by simp; omega)
    rw [e, h]
  · rfl
  · rfl

theorem lgv_tag_eq {i : Fin (n + 1)} {z z' : Fin (liftOne hS i (U.part i)).m → M}
    (hz : z ∈ (liftOne hS i (U.part i)).carrier) (hz' : z' ∈ (liftOne hS i (U.part i)).carrier)
    (h : ∀ j, z (Fin.natAdd (i : ℕ) j) = z' (Fin.natAdd (i : ℕ) j)) :
    D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z) =
      D.lgv (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i z') := by
  funext k
  by_cases hk : k.val < i
  · exact (lg_tag_low hz k hk).trans (lg_tag_low hz' k hk).symm
  · show D.lg _ = D.lg _
    rw [tag_high_eq h k (by omega)]

/-- The point `(1, …, 1, x)` of `𝕃_i(U_i)`. -/
def onesApp (i : ℕ) {m : ℕ} (x : Fin m → M) : Fin (i + m) → M :=
  Fin.append (fun _ : Fin i => (1 : M)) x

theorem onesApp_mem {i : Fin (n + 1)} {x : Fin (U.part i).m → M} (hx : x ∈ (U.part i).carrier) :
    onesApp (i : ℕ) x ∈ (liftOne hS i (U.part i)).carrier := by
  refine ⟨fun k => ?_, ?_⟩
  · show |D.vv (onesApp (i : ℕ) x (Fin.castAdd _ k) - 1)| < 1
    rw [onesApp, Fin.append_left, sub_self, D.vv_zero, abs_zero]; exact one_pos
  · show (fun j => onesApp (i : ℕ) x (Fin.natAdd (i : ℕ) j)) ∈ (U.part i).carrier
    simpa [onesApp] using hx

theorem tkFunV_onesApp (hS : TKClosed D S) (i : ℕ) {m : ℕ} :
    D.TKFunV S (onesApp (M := M) i (m := m)) := by
  refine tkFunV_of_coords fun k => ?_
  refine Fin.addCases (fun k => ?_) (fun j => ?_) k
  · simp only [onesApp, Fin.append_left]
    exact tkFun1_const (one_mem_of_closed hS)
  · simp only [onesApp, Fin.append_right]
    exact tkFun1_var j

/-- The code of the point `(1, …, 1, x, 0, i)` of `𝕃U`. -/
noncomputable def liftCode (hS : TKClosed D S) (U : D.GObj S n) (i : Fin (n + 1))
    (x : Fin (U.part i).m → M) : Fin ((liftG hS U).m + (liftG hS U).m + (liftG hS U).m) → M :=
  codeF D (Finset.univ.filter fun k : Fin (liftG hS U).m => (i : ℕ) ≤ k.val)
    (tagEmb (A := tagPos hS U) (liftOne hS i (U.part i)).m i (onesApp (i : ℕ) x))

theorem bijOn_liftCode (i : Fin (n + 1)) :
    Set.BijOn (liftCode hS U i) (U.part i).carrier
      (codesOf D (liftG hS U).carrier (liftG hS U).carrier i) := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun u hu => ?_⟩
  · have hz := onesApp_mem (hS := hS) hx
    have hp := (mem_liftG hS U).mpr ⟨i, _, hz, rfl⟩
    refine ⟨_, hp, hp, card_compl_frozenFS_liftG hz, ?_⟩
    rw [frozenFS_liftG hz]; rfl
  · obtain ⟨-, hl⟩ := codeF_inj e
    funext j
    have hb : (Fin.natAdd (i : ℕ) j : ℕ) < tagPos hS U + 1 := by
      have h1 := (Fin.natAdd (i : ℕ) j).2
      have h2 := liftOne_m_le (hS := hS) (U := U) i
      rw [liftOne_m] at h2
      omega
    have hk : (Fin.natAdd (i : ℕ) j : ℕ) < (liftOne hS i (U.part i)).m := by
      rw [liftOne_m]; exact (Fin.natAdd _ j).2
    have := congrFun hl ⟨(Fin.natAdd (i : ℕ) j : ℕ), hb⟩
    simp only [lgv, tagEmb, dif_pos hk] at this
    have e1 : (⟨(Fin.natAdd (i : ℕ) j : ℕ), hk⟩ : Fin (liftOne hS i (U.part i)).m) =
      Fin.natAdd (i : ℕ) j := rfl
    rw [e1] at this
    simp only [onesApp, Fin.append_right] at this
    rwa [lg_of_mem_K' ((U.part i).subK x hx j), lg_of_mem_K' ((U.part i).subK x' hx' j)] at this
  · obtain ⟨p, hp, -, hk, rfl⟩ := hu
    obtain ⟨j, z, hz, rfl⟩ := (mem_liftG hS U).mp hp
    rw [card_compl_frozenFS_liftG hz] at hk
    obtain rfl : j = i := Fin.ext hk
    refine ⟨fun j' => z (Fin.natAdd (j : ℕ) j'), hz.2, ?_⟩
    rw [liftCode, frozenFS_liftG hz]
    refine codeF_congr _ (lgv_tag_eq (onesApp_mem (hS := hS) hz.2) hz fun j' => ?_)
    simp [onesApp]

theorem tkFunV_liftCode (i : Fin (n + 1)) : D.TKFunV S (liftCode hS U i) :=
  ((tkFunV_onesApp hS i).comp (tkFunV_tagEmb hS i)).comp (tkFunV_codeF hS _)

end Lift

/-- **`𝕃U` read as an `RV`-pullback has the class of `U`.** -/
theorem Hyp4K.gcls_pullbackG_liftG (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n)
    (hL : D.TKDef S (liftG H.closed U).carrier) :
    H.gcls (pullbackG H.closed hL) = H.gcls U := by
  ext d
  rw [H.coeff_gcls_pullbackG', H.coeff_gcls]
  by_cases hd : d < n + 1
  · show _ = H.cvN U ((⟨d, hd⟩ : Fin (n + 1)) : ℕ)
    rw [H.cvN_of_lt U ⟨d, hd⟩]
    exact (H.cls_eq_of_bijOn (U.part ⟨d, hd⟩).tkDef (tkDef_codesOf H.closed hL hL d)
      (U.part _).subK (fun u hu => codesOf_subK hu) _ (tkFunV_liftCode ⟨d, hd⟩)
      (bijOn_liftCode ⟨d, hd⟩)).symm
  · rw [Hyp4K.cvN, dif_neg hd]
    have : codesOf D (liftG H.closed U).carrier (liftG H.closed U).carrier d = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, -, hk, -⟩
      obtain ⟨j, z, hz, rfl⟩ := (mem_liftG H.closed U).mp hp
      rw [card_compl_frozenFS_liftG hz] at hk
      have := j.2
      omega
    rw [this]
    exact H.cls_empty _

/-- **Lemma 4.14.** For a special bijection `T` on `𝕃U` (after padding), `U_T` — the graded
`lg`-data of `T(𝕃U)` — has the class of a blowup of `U`, i.e. is isomorphic in `Λ[*]` to a blowup
of `U`. -/
theorem Hyp4K.lemma_4_14 (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) {ℓ : ℕ}
    {Tc : List (SComp M ((liftG H.closed U).m + ℓ))}
    (hv : D.Valid S (padTo ℓ (liftG H.closed U).carrier) Tc)
    (hY : D.TKDef S (D.chainFun Tc '' padTo ℓ (liftG H.closed U).carrier)) :
    ∃ W : D.GObj S n, H.BlowupStar U W ∧ H.gcls W = H.gcls (pullbackG H.closed hY) := by
  have hL := (liftG H.closed U).tkDef
  have hpad := tkDef_padTo hL ℓ
  have h := H.cbstar_chain Tc hpad
    (isRVPullback_padTo (isRVPullback_liftG (hS := H.closed) (U := U)) ℓ) hv hY
  rw [H.gcls_padTo hL ℓ hpad, H.gcls_pullbackG_liftG U hL] at h
  exact H.exists_blowupStar U h

/-- **Lemma 4.14**, without the hypothesis that `T(𝕃U)` is `S`-definable: it follows from the
validity of `T` over `S` (`Valid.tkFunV_chainFun`). -/
theorem Hyp4K.lemma_4_14' (H : D.Hyp4K S) {n : ℕ} (U : D.GObj S n) {ℓ : ℕ}
    {Tc : List (SComp M ((liftG H.closed U).m + ℓ))}
    (hv : D.Valid S (padTo ℓ (liftG H.closed U).carrier) Tc) :
    ∃ W : D.GObj S n, H.BlowupStar U W ∧
      H.gcls W = H.gcls (pullbackG H.closed
        (tkDef_image (tkDef_padTo (liftG H.closed U).tkDef ℓ) hv.tkFunV_chainFun)) :=
  H.lemma_4_14 U hv _

end TKVFModel

end PseudoExp.Section2
