import Paper7.DNNFOriginalPublicMarkedDAG

/-! The strict comparison looks at the highest differing little-endian
digit, including the endpoint bit needed when the visible interval is
the entire name range. No loop ranges over the cardinality of names. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def Smaller (w x y : ℕ):Prop:=
  ∃j,j<w ∧ x.testBit j=false ∧ y.testBit j=true ∧ ∀k,k<w→j<k→x.testBit k=y.testBit k

theorem same_digits (x y w : ℕ) (hx:x<2^w) (hy:y<2^w) (same:∀i,i<w→x.testBit i=y.testBit i):x=y:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases h:i<w
  · exact same i h
  · have p:2^w≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le p),Nat.testBit_lt_two_pow (hy.trans_le p)]

theorem smaller_iff (w x y : ℕ) (hx:x<2^w) (hy:y<2^w):Smaller w x y↔x<y:=by
  induction w generalizing x y with
  | zero=>simp only [pow_zero] at hx hy;simp [Smaller,show x=0 by omega,show y=0 by omega]
  | succ w ih=>
    rw [pow_succ] at hx hy
    have dx:x/2<2^w:=by omega
    have dy:y/2<2^w:=by omega
    constructor
    · rintro ⟨j,hj,a,b,above⟩
      cases j with
      | zero=>
        have eq:=same_digits (x/2) (y/2) w dx dy (fun k hk=>by
          rw [←Nat.testBit_succ,←Nat.testBit_succ];exact above (k+1) (by omega) (by omega))
        have da:=Nat.mod_two_eq_zero_iff_testBit_zero.mpr a
        have db:=Nat.mod_two_eq_one_iff_testBit_zero.mpr b
        omega
      | succ j=>
        rw [Nat.testBit_succ] at a b
        have small:Smaller w (x/2) (y/2):=⟨j,by omega,a,b,fun k hk order=>by
          rw [←Nat.testBit_succ,←Nat.testBit_succ];exact above (k+1) (by omega) (by omega)⟩
        have :=(ih _ _ dx dy).mp small;omega
    · intro less
      by_cases lt:x/2<y/2
      · obtain ⟨j,hj,a,b,above⟩:=(ih _ _ dx dy).mpr lt
        refine ⟨j+1,by omega,(Nat.testBit_succ ..).trans a,(Nat.testBit_succ ..).trans b,?_⟩
        intro k hk h
        cases k with
        | zero=>omega
        | succ k=>rw [Nat.testBit_succ,Nat.testBit_succ];exact above k (by omega) (by omega)
      · have eq:x/2=y/2:=by omega
        refine ⟨0,by omega,Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega),Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega),?_⟩
        intro k _ hk
        cases k with | zero=>omega | succ k=>rw [Nat.testBit_succ,Nat.testBit_succ,eq]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.smaller_iff
