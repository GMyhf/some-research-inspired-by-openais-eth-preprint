import SharpFlowerNormalize
import SharpFlowerWinnerRaw

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower

theorem selected_nonempty {k : ℕ} (a : WinnerBranch k) (branch : a.branch) :
    (heart k a.hearth).Nonempty := by
  have win := a.branch_sound branch
  have sem : a.x.cost a.incumbent.1=a.incumbent.2 := win.2.2.2.1
  by_contra nil
  have eq : a.x.cost a.incumbent.1=(k+1)*(k+1) := by
    unfold ScanInput.cost
    apply if_neg
    intro yes
    exact nil yes.1
  rw [eq] at sem
  exact (Nat.ne_of_lt branch.2) sem.symm

theorem UnitsRequest.positive_units (x : UnitsRequest) (h : x.H.Nonempty) : 0<x.units.length := by
  obtain ⟨u,hu⟩ := h
  let j : Fin x.vars := ⟨u.val/2,by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    simpa [Nat.mul_comm] using u.isLt⟩
  have rem := Nat.div_add_mod u.val 2
  have mod_ := Nat.mod_lt u.val (by decide : 0<2)
  have one : u=evenLit j ∨ u=oddLit j := by
    rcases show u.val%2=0 ∨ u.val%2=1 by omega with z | o
    · left
      apply Fin.ext
      change u.val = u.val/2+u.val/2
      omega
    · right
      apply Fin.ext
      change u.val = u.val/2+u.val/2+1
      omega
  have valid : j∈List.finRange x.vars := by simp
  rcases one with e|e
  · have present : evenLit j∈x.H := e ▸ hu
    have in_ : ({oddLit j}:Finset (Fin (2*x.vars))) ∈ x.units := by
      apply List.mem_flatMap.mpr
      exact ⟨j,valid,by simp [present]⟩
    exact List.length_pos_of_mem in_
  · have present : oddLit j∈x.H := e ▸ hu
    have in_ : ({evenLit j}:Finset (Fin (2*x.vars))) ∈ x.units := by
      apply List.mem_flatMap.mpr
      exact ⟨j,valid,by simp [present]⟩
    exact List.length_pos_of_mem in_

theorem WinnerRaw.positive_pair {k : ℕ} (x : WinnerRaw k) :
    0<(x.data.scan.acc false x.data.scan.rows.length).length ∧
      0<(x.data.scan.acc true x.data.scan.rows.length).length := by
  have h := selected_nonempty x.w x.yes
  have cards : x.data.request.H.card = (heart k x.w.hearth).card := by
    have eq := congrArg (fun w : List Bool=>w.countP id) x.bitsEq
    simpa only [UnitsRequest.input,bits_weight] using eq
  have nonempty : x.data.request.H.Nonempty := Finset.card_pos.mp (cards ▸ Finset.card_pos.mpr h)
  have units := x.data.request.positive_units nonempty
  constructor
  · simp [RawScan.acc]
  · change 0<(_++(if true then x.data.request.units else [x.data.request.H])).length
    simp only [if_true,List.length_append]
    omega

end ETHSharpOuter.SparseDfs.Flower


