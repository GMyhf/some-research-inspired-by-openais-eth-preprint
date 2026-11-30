import Paper7.AlgebraPermissionBridgeIntervals

/-! Select an actual external connector, as a completeness proof for
the graph-only evaluator. A ring of arbitrary disjoint directed blocks
of width at most six, arbitrary disabled internal arcs, and singleton
reserved-path vertices is accepted for every setting. -/
namespace Paper7.PermissionBridgeRing
open Finset CycleCompletion HamiltonianClock PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLayout
  PermissionBridgeIntervals PermissionBridgeTerminal
open scoped Classical

variable {V B:Type} [Fintype V] [LinearOrder V] {m:ℕ} (G:Graph V) (root:V) (f:Spanning V)
  (p:B×Fin (m+1)↪V) (spine:∀b (j:Fin m),f.val (p (b,j.castSucc))=p (b,j.succ))
  (inner:∀x y,G x y=true→(∃b i j,x=p (b,i) ∧ y=p (b,j)) ∨ y=f.val x)
  (connectors:∀x,(∀b (j:Fin m),x≠p (b,j.castSucc))→G x (f.val x)=true)

include spine inner connectors in
theorem complete (width:m+1≤6):evaluate G root=some (Nat.card (Cycles G)):=by
  by_cases tiny:Fintype.card V≤6
  · simp only [evaluate,if_pos tiny,PermissionBridgeBrute.cycle_count]
  have first:∃s:V,∀b (j:Fin m),p (b,j.succ)≠s:=by
    by_cases known:Nonempty B
    · obtain ⟨b⟩:=known
      refine ⟨p (b,0),fun c j eq=>?_⟩
      exact Fin.succ_ne_zero j (congrArg Prod.snd (p.injective eq))
    · exact ⟨root,fun b=>False.elim (known ⟨b⟩)⟩
  obtain ⟨s,notFirst⟩:=first
  let before:=f.val.symm s
  let tm:=position f.val s f.property
  let L:=level p tm
  have enter:f.val before=s:=f.val.apply_symm_apply s
  have ext:∀b (j:Fin m),before≠p (b,j.castSucc):=by
    intro b j eq
    exact notFirst b j ((spine b j).symm.trans (((congrArg f.val eq).symm).trans enter))
  have key:G before s=true:=by simpa only [enter] using connectors before ext
  have inj:Function.Injective tm:=by intro x y eq;exact (orbit f.val s f.property).symm.injective (Fin.ext eq)
  have slots(b:B)(j:Fin (m+1)):tm (p (b,j))=tm (p (b,0))+j.val:=by
    induction j using Fin.induction with
    | zero=>simp
    | succ i ih=>
      have go:= (position_legal f.val s f.property).2 (p (b,i.castSucc)) (fun eq=>notFirst b i ((spine b i).symm.trans eq))
      change tm (f.val (p (b,i.castSucc)))=tm (p (b,i.castSucc))+1 at go
      rw [spine] at go
      change tm (p (b,i.succ))=tm (p (b,0))+(i.val+1)
      rw [go,ih];change tm (p (b,0))+i.val+1=tm (p (b,0))+(i.val+1);omega
  have steps(x y:V)(arc:delete G before s x y=true):(∃b i j,x=p (b,i) ∧ y=p (b,j)) ∨ tm y=tm x+1:=by
    simp only [delete,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at arc
    rcases inner x y arc.1 with inside|eq
    · exact Or.inl inside
    · right
      have out:y≠s:=fun same=>arc.2 ⟨f.val.injective (eq.symm.trans (same.trans enter.symm)),same⟩
      exact (congrArg tm eq).trans ((position_legal f.val s f.property).2 x (eq ▸ out))
  have shape_:=shape p tm inj slots (delete G before s) width steps
  have different:∃b,L b≠L s:=by
    by_contra! eq
    have size:=small p tm inj width (L s)
    have all:univ.filter (fun b=>level p tm b=L s)=univ:=eq_univ_of_forall (fun b=>mem_filter.mpr ⟨mem_univ _,eq b⟩)
    unfold PermissionBridgeLayout.Small at size;rw [all,card_univ] at size;omega
  exact PermissionBridgeCoverage.terminal G root before s key L shape_ different

#print axioms complete
end Paper7.PermissionBridgeRing
