import Paper7.NativeMersenneOppositeRows
import Paper7.NativeMersenneConcrete

/-! Group the true original 64 source entries of each occupied packet.
The opposite-group and target contributions use the same printed pins. -/
noncomputable section
namespace Paper7.NativeMersenne
open NativePhysicalSlots NativePackets NativeTiles FiniteTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket MvPolynomial
open scoped BigOperators

theorem group_product (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (two:2<2^a) (hk:k≤2^a/2)
    (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k) (p:Fin B):
    (∏g,entry ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) (chosenAddress s room β)
      p g (physicalPins a k s p g))=
      if cross:s p false≠s p true then packet R (origin a) (rootPoint a) (fun i:Fin k=>rowAnchor a i.val)
        Fin.val (labelFor (β ⟨p,cross⟩)) (fun i:Fin (2^a/2)=>otherColumn a i.val) else 1:=by
  classical
  simp only [entry,real_powers R a two s room β p,mul_one]
  by_cases cross:s p false≠s p true
  · rw [dif_pos cross]
    let A:R:=rowSum (labelFor (β ⟨p,cross⟩)) (fun i b=>mode (origin a) (rootPoint a) (rowAnchor a i.val) 2 b.val (1:R))
    let U:R:=∏i:Fin (2^a/2),fixedPin R (origin a) (rootPoint a) (otherColumn a i.val)
    let C g:=coeff (chosenAddress s room β p g)
      (rowPolynomial ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) p g (physicalPins a k s p g))
    have each (g:Fin groups):C g=(if g=s p true then A else 1)*(if g=s p false then U else 1):=by
      by_cases h:g=s p true
      · subst g;rw [if_pos rfl,if_neg cross.symm,mul_one];exact printed_target R a positive hk s p cross room β
      by_cases lo:g=s p false
      · subst g;rw [if_neg cross,if_pos rfl,one_mul];exact opposite_rows R a positive two s p cross room β
      rw [if_neg h,if_neg lo,one_mul];exact unlit_rows R a positive s p g cross h lo room β
    change (∏g,C g)=A*U
    simp only [each,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  · rw [dif_neg cross];apply Finset.prod_eq_one;intro g _;exact blank_rows R a positive s p g (not_ne_iff.mp cross) room β

def networkBits (a k:ℕ) (s:Symbols B groups) (g:Fin groups):Bits ((fullSheet a B).tile s 0) g:=
  (fun p=>(physicalPins a k s p g).1,fun p r j=>(physicalPins a k s p g).2 ⟨r,j⟩)

theorem retained_bits (a k:ℕ) (s:Symbols B groups) (g:Fin groups) (p:Fin B):
    packetBits ((fullSheet a B).tile s 0) g (networkBits a k s g) p=physicalPins a k s p g:=by
  apply Prod.ext rfl;funext x;rfl

def pinnedMatch (R:Type) [CommRing R] (a k:ℕ) (s:Symbols B groups) (g:Fin groups)
    (x:Bits ((fullSheet a B).tile s 0) g):R:=if x=networkBits a k s g then 1 else 0

theorem product_active {I M:Type*} [Fintype I] [CommMonoid M] (p:I→Prop) [DecidablePred p] (f:{i:I // p i}→M):
    (∏i,if h:p i then f ⟨i,h⟩ else 1)=∏i,f i:=by
  let z (i:I):M:=if h:p i then f ⟨i,h⟩ else 1
  have yes (i:{x:I // p x}):z i.val=f i:=dif_pos i.property
  have no (i:{x:I // ¬p x}):z i.val=1:=dif_neg i.property
  change (∏i,z i)=_
  rw [←Fintype.prod_subtype_mul_prod_subtype p z];simp only [yes,no,Finset.prod_const_one,mul_one]

theorem matched_values (R:Type) [CommRing R] (a:ℕ) (positive:0<a) (two:2<2^a) (hk:k≤2^a/2)
    (s:Symbols B groups) (room:2*k≤n) (β:Picked s→AddressOf (Fin (2*k)) k):
    (∏g,value ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) (pinnedMatch R a k s) (chosenAddress s room β) g)=
    ∏p:Picked s,packet R (origin a) (rootPoint a) (fun i:Fin k=>rowAnchor a i.val) Fin.val (labelFor (β p))
      (fun i:Fin (2^a/2)=>otherColumn a i.val):=by
  classical
  have one (g:Fin groups):
    value ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) (pinnedMatch R a k s) (chosenAddress s room β) g=
    ∏p,entry ((fullSheet a B).tile s 0) s positive (rootPoint a) (1:R) (chosenAddress s room β) p g (physicalPins a k s p g):=by
    rw [value,Finset.sum_eq_single (networkBits a k s g)]
    · simp [pinnedMatch,retained_bits]
    · intro x _ neq;rw [pinnedMatch,if_neg neq,zero_mul]
    · simp
  simp only [one];rw [Finset.prod_comm];simp only [group_product R a positive two hk s room β]
  exact product_active (fun p:Fin B=>s p false≠s p true)
    (fun p:Picked s=>packet R (origin a) (rootPoint a) (fun i:Fin k=>rowAnchor a i.val) Fin.val
      (labelFor (β p)) (fun i:Fin (2^a/2)=>otherColumn a i.val)) 

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.matched_values
