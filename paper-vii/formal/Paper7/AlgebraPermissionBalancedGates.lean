import Paper7.AlgebraPermissionPositiveSupport

/-! Shared positive circuits have at most one distinct polynomial per
actual binary gate. Every output monomial of the target degree has a
balanced gate whose whole support can independently replace it. -/
namespace Paper7.PermissionBalancedGates
open Finset MvPolynomial TreeDescent PermissionSignedParts PermissionPositiveSupport
open scoped Classical BigOperators
noncomputable section
variable {I O J K:Type}[Field K][LinearOrder K]

def bag :{I O:Type}→Circuit K I O→(I→P J K)→Finset (P J K)
  | _,_,.wiring _,_=>∅
  | _,_,.gate op a b,x=>{op.eval (Wire.evalMap C x a) (Wire.evalMap C x b)}
  | _,_,.seq p q,x=>bag p x ∪ bag q (p.evalMap C x)
  | _,_,.par p q,x=>bag p x ∪ bag q x
  | _,_,.bundle ps,x=>univ.biUnion fun i=>bag (ps i) x

theorem size (p:Circuit K I O)(x:I→P J K):(bag p x).card≤p.gates:=by
  induction p with
  | wiring f=>simp [bag,Circuit.gates]
  | gate o a b=>simp [bag,Circuit.gates]
  | seq p q ih jh=>exact (card_union_le _ _).trans (Nat.add_le_add (ih x) (jh _))
  | par p q ih jh=>exact (card_union_le _ _).trans (Nat.add_le_add (ih x) (jh x))
  | bundle ps ih=>exact card_biUnion_le.trans (sum_le_sum fun i _=>ih i x)

omit [LinearOrder K] in
theorem low {d q:ℕ}(small:3*q<d)(T A:P J K)(h:A.IsHomogeneous q)(pool:Finset (P J K)):
    path d T pool A:=by
  intro u mem c frame bound
  have eq:u.degree=q:=by_contra fun ne=>mem_support_iff.mp mem (h.coeff_eq_zero ne)
  omega

omit [LinearOrder K] in
theorem wire_path {d:ℕ}(pos:0<d)(T:P J K)(pool:Finset (P J K))(x:I→P J K)(base:∀i,path d T pool (x i))
    (w:Wire K I):path d T pool (Wire.evalMap C x w):=by
  cases w with | inl i=>exact base i | inr c=>exact low (by omega) T _ (isHomogeneous_C _ _) pool

variable [IsStrictOrderedRing K]

theorem through (p:Circuit K I O)(good:PermissionPositiveCircuit.safe p){d:ℕ}(pos:0<d)
    (T:P J K)(x:I→P J K)(nn:∀i,Nonneg (x i))(pool:Finset (P J K))(base:∀i,path d T pool (x i)):
    ∀o,path d T (pool∪bag p x) (p.evalMap C x o):=by
  induction p generalizing pool with
  | wiring f=>intro o;simpa only [bag,union_empty] using wire_path pos T pool x base (f o)
  | gate op a b=>
    intro o
    apply binary op d T _ _ _
      (PermissionPositiveCircuit.wire_value a good.1 x nn)
      (PermissionPositiveCircuit.wire_value b good.2 x nn)
    · exact enlarge subset_union_left (wire_path pos T pool x base a)
    · exact enlarge subset_union_left (wire_path pos T pool x base b)
    · exact mem_union_right _ (mem_singleton_self _)
  | seq p q ih jh=>
    have pre:=ih good.1 x nn pool base
    have post:=jh good.2 _ (PermissionPositiveCircuit.value p good.1 x nn) _ pre
    simpa only [bag,union_assoc] using post
  | par p q ih jh=>
    rintro (a|b)
    · exact enlarge (union_subset_union (by rfl) subset_union_left) (ih good.1 x nn pool base a)
    · exact enlarge (union_subset_union (by rfl) subset_union_right) (jh good.2 x nn pool base b)
  | bundle ps ih=>
    intro i
    exact enlarge (union_subset_union (by rfl) (subset_biUnion_of_mem _ (mem_univ i))) (ih i (good i) x nn pool base ())

theorem original (p:Circuit K I O)(good:PermissionPositiveCircuit.safe p)(o:O){d:ℕ}(large:4≤d)
    (m:Mon I)(member:m∈(p.evalMap C X o).support)(degree:m.degree=d):
    hit d (p.evalMap C X o) (bag p X) m:=by
  let T:=p.evalMap C X o
  have base(i:I):path d T ∅ (X i):=low (by omega) T _ (isHomogeneous_X _ _) _
  have h:=through p good (by omega:0<d) T X nonnegX ∅ base o
  have f:frame T T 0:=fun v hv=>by simpa only [add_zero] using hv
  simpa only [empty_union,add_zero] using h m member 0 f (by omega)

#print axioms size
#print axioms through
#print axioms original
end
end Paper7.PermissionBalancedGates
