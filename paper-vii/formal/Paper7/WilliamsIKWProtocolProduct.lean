import Paper7.WilliamsIKWProtocolGridMachine

/-! Multiplication of an input-length list of fixed-width signed words,
including an empty row or a completely empty conjunction. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
theorem product_file {α : Type} {s : α→Files.Word} {n w : α→ℕ} (f : (x:α)→Fin (n x)→ℤ)
    (width : N s w) (positive : ∀x,0<w x) (count : N s n)
    (entries : Words.Out (key s (n:=n)) (w∘Sigma.fst) (fun i=>f i.1 i.2)) :
    Words.Out s w (fun x=>∏j,f x j) := by
  let active:=fun x=>decide (0<n x)
  apply PermissionBridgeOrdinary.cases_file _ _ active (lt_ (const s 0) count)
  · let X:={x:α // active x=false}
    let mem:=fun x:X=>x.val
    have one : Words.Out (s∘mem) (w∘mem) (fun _=>1) := Words.nat_word _ _ (fun _=>1)
      (fun x=>Nat.pow_le_pow_right (by decide:0<2) (positive x.val)) (width.reindex mem) (const _ 1)
    apply one.congr
    intro x
    have empty_ : Finset.univ = (∅ : Finset (Fin (n x.val))) := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      exact (of_decide_eq_false x.property) (Nat.zero_lt_of_lt i.isLt)
    simp only [empty_,Finset.prod_empty,Function.comp_apply,mem]
  · let X:={x:α // active x=true}
    let mem:=fun x:X=>x.val
    let tag:=fun z:Item (n∘mem)=>(⟨mem z.1,z.2⟩:Item n)
    exact Words.Fold.apply_ (s∘mem) (w∘mem) (n∘mem) (fun x=>f x.val) true (fun x=>positive x.val)
      (fun x=>of_decide_eq_true x.property) (width.reindex mem) (count.reindex mem) (entries.reindex tag)
theorem listed_product {I : Type} (xs : List I) (f : I→ℤ) : (∏i:Fin xs.length,f (xs.get i))=(xs.map f).prod := by
  rw [←List.prod_ofFn]
  apply congrArg List.prod
  exact (List.map_ofFn (f:=xs.get) (g:=f)).symm.trans (congrArg (List.map f) (List.ofFn_get xs))
end Paper7.WilliamsIKW.SumCheck
#print axioms Paper7.WilliamsIKW.SumCheck.product_file
