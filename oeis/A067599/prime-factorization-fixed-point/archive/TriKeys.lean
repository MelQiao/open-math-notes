import TriTable

/-! # Distinctness of the 713 integer prefixes -/

namespace DecimalFixedPoint.Tri

namespace Tree

private def keys : Tree → ℕ → ℕ → Bool
  | .leaf, _, _ => true
  | .node m a l r, lo, hi =>
    decide (lo ≤ m ∧ m < hi) &&
    (match a with | .no _ _ => true | .yes w => decide (w.x.m = m)) &&
    keys l lo m && keys r (m+1) hi

private theorem keys_sound {t : Tree} {lo hi : ℕ} (hk : keys t lo hi = true) :
    let ms := t.rows.map (Family.m ∘ Record.x)
    (∀ z ∈ ms, lo ≤ z ∧ z < hi) ∧ ms.Nodup := by
  induction t generalizing lo hi with
  | leaf => simp [rows]
  | node m a l r ih₁ ih₂ =>
    simp only [keys,Bool.and_eq_true,decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨hl,hh⟩,ha⟩,h₁⟩,h₂⟩ := hk
    obtain ⟨hx,hxl⟩ := ih₁ h₁
    obtain ⟨hy,hyl⟩ := ih₂ h₂
    let ns := l.rows.map (Family.m ∘ Record.x) ++ r.rows.map (Family.m ∘ Record.x)
    have hab : ∀ z ∈ ns, lo ≤ z ∧ z < hi ∧ z ≠ m := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · have := hx z hz
        omega
      · have := hy z hz
        omega
    have hd : ns.Nodup := by
      refine List.nodup_append.mpr ⟨hxl,hyl,?_⟩
      intro x hxm y hym
      have := hx x hxm
      have := hy y hym
      omega
    cases a with
    | no =>
      simp only [rows,List.map_append]
      exact ⟨fun z hz => ⟨(hab z hz).1,(hab z hz).2.1⟩,hd⟩
    | yes w =>
      have hm : w.x.m = m := of_decide_eq_true ha
      simp only [rows,List.map_cons,List.map_append,Function.comp_apply,hm]
      refine ⟨?_,List.nodup_cons.mpr ⟨fun hz => (hab m hz).2.2 rfl,hd⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hl,hh⟩
      · exact ⟨(hab z hz).1,(hab z hz).2.1⟩

end Tree

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem distinct : (catalogue.rows.map (Family.m ∘ Record.x)).Nodup :=
  (Tree.keys_sound (t := catalogue) (lo := 0) (hi := 10^14) (by decide +kernel)).2

theorem distinct_live : (catalogue.live.map Family.m).Nodup := by
  rw [Tree.live,List.map_map]
  exact List.Nodup.sublist (List.filter_sublist.map _) distinct

end DecimalFixedPoint.Tri
