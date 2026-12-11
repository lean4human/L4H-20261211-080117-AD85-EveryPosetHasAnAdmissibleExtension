import Target

/-- The lexicographic extension and its vertical fibers from Ma and Zhang's
version-2 manuscript, Proposition `existence` (CC BY 4.0). -/
theorem wishpool_solution : wishpool_target_prop := by
  intro P _
  let fiber (p : P) : Set (P ×ₗ ℕ) := {x | (ofLex x).1 = p}
  refine ⟨P ×ₗ ℕ, inferInstance, ⟨Set.range fiber, ?_, ?_⟩, ⟨?_⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      have h : toLex (p, 0) ∈ fiber p := rfl
      rw [hp] at h
      exact h
    · intro x
      refine ⟨fiber (ofLex x).1, ⟨⟨(ofLex x).1, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨⟨p, rfl⟩, hx⟩
      change (ofLex x).1 = p at hx
      rw [hx]
  · rintro _ ⟨p, rfl⟩
    have fiberIso : ℕ ≃o fiber p :=
      { toFun := fun n => ⟨toLex (p, n), rfl⟩
        invFun := fun x => (ofLex x.val).2
        left_inv := fun _ => rfl
        right_inv := by
          intro x
          apply Subtype.ext
          apply ofLex.injective
          exact Prod.ext x.property.symm rfl
        map_rel_iff' := by
          intro m n
          change toLex (p, m) ≤ toLex (p, n) ↔ m ≤ n
          simp [Prod.Lex.toLex_le_toLex] }
    exact ⟨fiberIso.symm⟩
  · refine { toFun := fun p => toLex (p, 0), inj' := ?_, map_rel_iff' := ?_ }
    · intro p q h
      exact congrArg (fun x : P ×ₗ ℕ => (ofLex x).1) h
    · intro p q
      change toLex (p, (0 : ℕ)) ≤ toLex (q, 0) ↔ p ≤ q
      simpa only [Prod.Lex.toLex_le_toLex, le_refl, and_true] using
        (le_iff_lt_or_eq (a := p) (b := q)).symm
