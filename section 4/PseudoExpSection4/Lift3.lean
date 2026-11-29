module

public import PseudoExpSection4.Lift2

/-!
# `𝕃_{j+1}(C) ≅ 𝕃_{j+1}(C × Q) ⊔ 𝕃_j(C)`

The points of `𝕃_{j+1}(C) = (1 + 𝔪)^{j+1} × C` whose coordinate `j` is not `1` correspond, by
`(1 + 𝔪) ∖ {1} ≅ (1 + 𝔪) × Q` in that coordinate (`OneAddSplit`), to `𝕃_{j+1}(C × Q)`; those whose
coordinate `j` is `1` correspond to `𝕃_j(C)`.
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

theorem Hyp4K.mem_Q_iff (H : D.Hyp4K S) (z : Fin 2 → M) :
    z ∈ H.Q.carrier ↔ D.InQ (z 0) (z 1) := by
  constructor
  · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩)
    · exact ⟨h0, h1, Or.inl ⟨h2, h3, h4⟩⟩
    · exact ⟨h0, h1, Or.inr ⟨h2, h3, h4⟩⟩
  · rintro ⟨h0, h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩
    · exact Or.inl ⟨h0, h1, h2, h3, h4⟩
    · exact Or.inr ⟨h0, h1, h2, h3, h4⟩

variable (j c : ℕ)

/-- The coordinate `j` of `VF^{j + 1 + c}`. -/
abbrev cj : Fin (j + 1 + c) := ⟨j, by omega⟩

/-- Forward map on the points with coordinate `j` not `1`. -/
noncomputable def psi1 (D : TKVFModel hT hexp M) (z : Fin (j + 1 + c) → M) :
    Fin (j + 1 + (c + 2)) → M := fun k =>
  if h : k.val < j + 1 + c then
    (if k.val = j then (z (cj j c) - 1) / D.lg (z (cj j c) - 1) else z ⟨k, h⟩)
  else if k.val = j + 1 + c then D.ac (z (cj j c) - 1) else D.vv (z (cj j c) - 1)

/-- Inverse of `psi1`. -/
noncomputable def iota1 (D : TKVFModel hT hexp M) (w : Fin (j + 1 + (c + 2)) → M) :
    Fin (j + 1 + c) → M := fun k =>
  if k.val = j then
    1 + w ⟨j, by omega⟩ * D.qPt (w ⟨j + 1 + c, by omega⟩) (w ⟨j + 1 + c + 1, by omega⟩)
  else w ⟨k, by omega⟩

/-- Forward map on the points with coordinate `j` equal to `1`: delete it. -/
def psi2 (z : Fin (j + 1 + c) → M) : Fin (j + c) → M := fun k =>
  if k.val < j then z ⟨k, by have := k.2; omega⟩ else z ⟨k + 1, by have := k.2; omega⟩

/-- Inverse of `psi2`: insert `1`. -/
def iota2 (v : Fin (j + c) → M) : Fin (j + 1 + c) → M := fun k =>
  if h : k.val < j then v ⟨k, by omega⟩
  else if h' : k.val = j then 1 else v ⟨k - 1, by have := k.2; omega⟩

variable {j c}

/-! ### Coordinates -/

theorem psi1_low (z : Fin (j + 1 + c) → M) (k : Fin (j + 1 + (c + 2))) (hk : k.val < j + 1 + c)
    (hkj : k.val ≠ j) : psi1 j c D z k = z ⟨k, hk⟩ := by
  simp [psi1, hk, hkj]

theorem psi1_j (z : Fin (j + 1 + c) → M) :
    psi1 j c D z ⟨j, by omega⟩ = (z (cj j c) - 1) / D.lg (z (cj j c) - 1) := by
  simp [psi1, show j < j + 1 + c by omega]

theorem psi1_a (z : Fin (j + 1 + c) → M) :
    psi1 j c D z ⟨j + 1 + c, by omega⟩ = D.ac (z (cj j c) - 1) := by
  simp [psi1]

theorem psi1_b (z : Fin (j + 1 + c) → M) :
    psi1 j c D z ⟨j + 1 + c + 1, by omega⟩ = D.vv (z (cj j c) - 1) := by
  simp [psi1]

theorem iota1_j (w : Fin (j + 1 + (c + 2)) → M) :
    iota1 j c D w (cj j c) =
      1 + w ⟨j, by omega⟩ * D.qPt (w ⟨j + 1 + c, by omega⟩) (w ⟨j + 1 + c + 1, by omega⟩) := by
  simp [iota1]

theorem iota1_ne (w : Fin (j + 1 + (c + 2)) → M) (k : Fin (j + 1 + c)) (hk : k.val ≠ j) :
    iota1 j c D w k = w ⟨k, by omega⟩ := by
  simp [iota1, hk]

theorem psi2_low (z : Fin (j + 1 + c) → M) (k : Fin (j + c)) (hk : k.val < j) :
    psi2 j c z k = z ⟨k, by omega⟩ := by simp [psi2, hk]

theorem psi2_high (z : Fin (j + 1 + c) → M) (k : Fin (j + c)) (hk : j ≤ k.val) :
    psi2 j c z k = z ⟨k + 1, by have := k.2; omega⟩ := by simp [psi2, show ¬ k.val < j by omega]

theorem iota2_low (v : Fin (j + c) → M) (k : Fin (j + 1 + c)) (hk : k.val < j) :
    iota2 j c v k = v ⟨k, by omega⟩ := by simp [iota2, hk]

theorem iota2_j (v : Fin (j + c) → M) : iota2 j c v (cj j c) = 1 := by simp [iota2]

theorem iota2_high (v : Fin (j + c) → M) (k : Fin (j + 1 + c)) (hk : j < k.val) :
    iota2 j c v k = v ⟨k - 1, by have := k.2; omega⟩ := by
  simp [iota2, show ¬ k.val < j by omega, show k.val ≠ j by omega]

/-! ### Definability -/

theorem tkFunV_psi1 {P : Set M} (hP1 : (1 : M) ∈ P) : D.TKFunV P (psi1 (M := M) j c D) := by
  refine tkFunV_of_coords fun k => ?_
  have hz : D.TKFun1 P fun z : Fin (j + 1 + c) → M => z (cj j c) - 1 :=
    (tkFun1_var _).sub (tkFun1_const hP1)
  by_cases h : k.val < j + 1 + c
  · by_cases h' : k.val = j
    · have e : (fun z : Fin (j + 1 + c) → M => psi1 j c D z k) =
          fun z => (z (cj j c) - 1) / D.lg (z (cj j c) - 1) := by
        funext z; simp only [psi1, dif_pos h, if_pos h']
      rw [e]; exact hz.div hz.lg
    · have e : (fun z : Fin (j + 1 + c) → M => psi1 j c D z k) = fun z => z ⟨k, h⟩ := by
        funext z; simp only [psi1, dif_pos h, if_neg h']
      rw [e]; exact tkFun1_var _
  · by_cases h' : k.val = j + 1 + c
    · have e : (fun z : Fin (j + 1 + c) → M => psi1 j c D z k) =
          fun z => D.ac (z (cj j c) - 1) := by
        funext z; simp only [psi1, dif_neg h, if_pos h']
      rw [e]; exact hz.ac
    · have e : (fun z : Fin (j + 1 + c) → M => psi1 j c D z k) =
          fun z => D.vv (z (cj j c) - 1) := by
        funext z; simp only [psi1, dif_neg h, if_neg h']
      rw [e]; exact hz.vv

theorem tkFunV_psi2 {P : Set M} : D.TKFunV P (psi2 (M := M) j c) := by
  refine tkFunV_of_coords fun k => ?_
  by_cases h : k.val < j
  · have e : (fun z : Fin (j + 1 + c) → M => psi2 j c z k) = fun z => z ⟨k, by omega⟩ := by
      funext z; simp only [psi2, if_pos h]
    rw [e]; exact tkFun1_var _
  · have e : (fun z : Fin (j + 1 + c) → M => psi2 j c z k) =
        fun z => z ⟨k + 1, by have := k.2; omega⟩ := by
      funext z; simp only [psi2, if_neg h]
    rw [e]; exact tkFun1_var _

/-! ### The key identity -/

theorem Hyp4K.liftOne_blowup (H : D.Hyp4K S) (j : ℕ) (C : D.KObj S) :
    (liftOne H.closed (j + 1) C).Iso
      (vsum H.closed (liftOne H.closed (j + 1) (C.prod H.Q)) (liftOne H.closed j C)) := by
  set hS := H.closed
  have hS0 := zero_mem_of_closed hS
  have hS1 := one_mem_of_closed hS
  set c := C.m
  set L1 := liftOne hS (j + 1) C
  set LQ := liftOne hS (j + 1) (C.prod H.Q)
  set L0 := liftOne hS j C
  -- membership in the lifts, coordinatewise
  have memL1 : ∀ z : Fin (j + 1 + c) → M, z ∈ L1.carrier ↔
      (∀ k : Fin (j + 1), D.OneAddM (z ⟨k, by omega⟩)) ∧
        (fun l : Fin c => z ⟨j + 1 + l, by omega⟩) ∈ C.carrier := fun z => Iff.rfl
  have memL0 : ∀ v : Fin (j + c) → M, v ∈ L0.carrier ↔
      (∀ k : Fin j, D.OneAddM (v ⟨k, by omega⟩)) ∧
        (fun l : Fin c => v ⟨j + l, by omega⟩) ∈ C.carrier := fun v => Iff.rfl
  have memLQ : ∀ w : Fin (j + 1 + (c + 2)) → M, w ∈ LQ.carrier ↔
      (∀ k : Fin (j + 1), D.OneAddM (w ⟨k, by omega⟩)) ∧
        (fun l : Fin c => w ⟨j + 1 + l, by omega⟩) ∈ C.carrier ∧
        D.InQ (w ⟨j + 1 + c, by omega⟩) (w ⟨j + 1 + c + 1, by omega⟩) := by
    intro w
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (H.mem_Q_iff _).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (H.mem_Q_iff _).mpr h3⟩
  set P1 := {z ∈ L1.carrier | z (cj j c) ≠ 1}
  set P2 := {z ∈ L1.carrier | z (cj j c) = 1}
  -- `psi1` is a bijection `P1 → 𝕃_{j+1}(C × Q)`
  have hb1 : Set.BijOn (psi1 j c D) P1 LQ.carrier := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · obtain ⟨⟨hz1, hz2⟩, hzj⟩ := hz
      have ht : D.OneAddM (z (cj j c)) := hz1 ⟨j, by omega⟩
      obtain ⟨hr, hq⟩ := D.toSignedValuedData.split_forward ht hzj
      refine (memLQ _).mpr ⟨fun k => ?_, ?_, ?_⟩
      · by_cases hk : k.val = j
        · have : (⟨k, by omega⟩ : Fin (j + 1 + (c + 2))) = ⟨j, by omega⟩ := Fin.ext hk
          rw [this, psi1_j]; exact hr
        · rw [psi1_low z _ (by simp; omega) (by simpa using hk)]
          exact hz1 k
      · have : (fun l : Fin c => psi1 j c D z ⟨j + 1 + l, by omega⟩) =
            fun l : Fin c => z ⟨j + 1 + l, by omega⟩ := by
          funext l; rw [psi1_low z _ (by simp) (by simp only; omega)]
        rw [this]; exact hz2
      · rw [psi1_a, psi1_b]; exact hq
    · obtain ⟨⟨-, -⟩, hzj⟩ := hz
      obtain ⟨⟨-, -⟩, hzj'⟩ := hz'
      funext k
      by_cases hk : k.val = j
      · have hkk : k = cj j c := Fin.ext hk
        subst hkk
        have e1 := congrFun e ⟨j, by omega⟩
        have e2 := congrFun e ⟨j + 1 + c, by omega⟩
        have e3 := congrFun e ⟨j + 1 + c + 1, by omega⟩
        rw [psi1_j, psi1_j] at e1
        rw [psi1_a, psi1_a] at e2
        rw [psi1_b, psi1_b] at e3
        rw [← D.toSignedValuedData.split_left_inv hzj, ← D.toSignedValuedData.split_left_inv hzj',
          e1, e2, e3]
      · have := congrFun e ⟨k, by omega⟩
        rwa [psi1_low z _ k.2 hk, psi1_low z' _ k.2 hk] at this
    · obtain ⟨hw1, hw2, hwq⟩ := (memLQ w).mp hw
      have hr : D.OneAddM (w ⟨j, by omega⟩) := hw1 ⟨j, by omega⟩
      obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := D.toSignedValuedData.split_inv hr hwq
      refine ⟨iota1 j c D w, ⟨(memL1 _).mpr ⟨fun k => ?_, ?_⟩, ?_⟩, ?_⟩
      · by_cases hk : k.val = j
        · have : (⟨k, by omega⟩ : Fin (j + 1 + c)) = cj j c := Fin.ext hk
          rw [this, iota1_j]; exact hz1
        · rw [iota1_ne w _ (by simpa using hk)]; exact hw1 k
      · have : (fun l : Fin c => iota1 j c D w ⟨j + 1 + l, by omega⟩) =
            fun l : Fin c => w ⟨j + 1 + l, by omega⟩ := by
          funext l; rw [iota1_ne w _ (by simp only; omega)]
        rw [this]; exact hw2
      · rw [iota1_j]; exact hz2
      · funext k
        by_cases hk : k.val < j + 1 + c
        · by_cases hkj : k.val = j
          · rcases k with ⟨kv, hkv⟩
            simp only at hkj
            subst hkj
            rw [psi1_j, iota1_j]; exact hz3
          · rw [psi1_low _ _ hk hkj, iota1_ne w _ hkj]
        · by_cases hk' : k.val = j + 1 + c
          · rcases k with ⟨kv, hkv⟩
            simp only at hk'
            subst hk'
            rw [psi1_a, iota1_j]; exact hz4
          · rcases k with ⟨kv, hkv⟩
            simp only at hk hk'
            obtain rfl : kv = j + 1 + c + 1 := by omega
            rw [psi1_b, iota1_j]; exact hz5
  -- `psi2` is a bijection `P2 → 𝕃_j(C)`
  have hb2 : Set.BijOn (psi2 j c) P2 L0.carrier := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun v hv => ?_⟩
    · obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
      refine (memL0 _).mpr ⟨fun k => ?_, ?_⟩
      · rw [psi2_low z _ (by simp)]; exact hz1 ⟨k, by omega⟩
      · have : (fun l : Fin c => psi2 j c z ⟨j + l, by omega⟩) =
            fun l : Fin c => z ⟨j + 1 + l, by omega⟩ := by
          funext l; rw [psi2_high z _ (by simp)]; congr 1; ext; simp; omega
        rw [this]; exact hz2
    · obtain ⟨-, hzj⟩ := hz
      obtain ⟨-, hzj'⟩ := hz'
      funext k
      rcases lt_trichotomy k.val j with hk | hk | hk
      · have := congrFun e ⟨k, by omega⟩
        rwa [psi2_low z _ hk, psi2_low z' _ hk] at this
      · have : k = cj j c := Fin.ext hk
        subst this; rw [hzj, hzj']
      · have := congrFun e ⟨k - 1, by have := k.2; omega⟩
        rw [psi2_high z _ (by simp; omega), psi2_high z' _ (by simp; omega)] at this
        have hk' : (⟨k - 1 + 1, by have := k.2; omega⟩ : Fin (j + 1 + c)) = k :=
          Fin.ext (by simp; omega)
        simp only [hk'] at this
        exact this
    · obtain ⟨hv1, hv2⟩ := (memL0 v).mp hv
      refine ⟨iota2 j c v, ⟨(memL1 _).mpr ⟨fun k => ?_, ?_⟩, iota2_j v⟩, ?_⟩
      · rcases Nat.lt_or_ge k.val j with hk | hk
        · rw [iota2_low v _ (by simpa using hk)]; exact hv1 ⟨k, hk⟩
        · have : (⟨k, by omega⟩ : Fin (j + 1 + c)) = cj j c := Fin.ext (by simp; omega)
          rw [this, iota2_j]
          show |D.vv (1 - 1)| < 1
          rw [sub_self, D.vv_zero, abs_zero]; exact one_pos
      · have : (fun l : Fin c => iota2 j c v ⟨j + 1 + l, by omega⟩) =
            fun l : Fin c => v ⟨j + l, by omega⟩ := by
          funext l; rw [iota2_high v _ (by simp only; omega)]; congr 1; ext; simp
        rw [this]; exact hv2
      · funext k
        rcases Nat.lt_or_ge k.val j with hk | hk
        · rw [psi2_low _ _ hk, iota2_low v _ (by simpa using hk)]
        · rw [psi2_high _ _ hk, iota2_high v _ (by simp only; omega)]
          congr 1
  -- glue
  have hP1 : D.TKDef S P1 := L1.tkDef.inter (tkDef_eq (tkFun1_var _) (tkFun1_const hS1)).compl
  have hP2 : D.TKDef S P2 := L1.tkDef.inter (tkDef_eq (tkFun1_var _) (tkFun1_const hS1))
  refine VFObj.iso_of_pieces hS0 ![P1, P2] ![jL _ _ '' LQ.carrier, jR _ _ '' L0.carrier]
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    · exact hP1
    · exact hP2
  · rw [iUnion_two]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_union, Set.mem_setOf_eq,
      P1, P2]
    tauto
  · rw [iUnion_two, vsum_carrier]; rfl
  · refine pairwise_two (Set.disjoint_left.mpr fun z h1 h2 => h1.2 h2.2)
  · exact pairwise_two (jL_jR_disjoint _ _ _ _)
  · intro k; fin_cases k
    · exact ⟨jL _ _ ∘ psi1 j c D, (tkFunV_psi1 hS1).comp (jL_tk hS _ _),
        (jL_inj _ _).injOn.bijOn_image.comp hb1⟩
    · exact ⟨jR _ _ ∘ psi2 j c, tkFunV_psi2.comp (jR_tk hS _ _),
        (jR_inj _ _).injOn.bijOn_image.comp hb2⟩

end TKVFModel

end PseudoExp.Section2
