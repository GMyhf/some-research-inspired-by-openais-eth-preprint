import Paper7.AlgebraPermissionHighGrid
import Paper7.AlgebraPermissionHighMatrix

/-! Every requested count bit under the exact vertex condition has a
full binary minor on the two actual sides of any balanced physical cut.
The degenerate zero-outer-vertex case uses the closed fixed path itself. -/
namespace Paper7.PermissionHighMinor
open HCSwitch PermissionBalancedFour PermissionBalancedMinor PermissionFourTables PermissionFourDeterminant
  PermissionBalancedCut PermissionHighBit PermissionHighPieces PermissionHighGrid PermissionHighMatrix
open scoped Classical
noncomputable section
variable {N K:ℕ}(C:Fin N×Fin N→Bool)(root:Fin N)(copy:Fin K)

theorem mixed {k:ℕ}(fit:4*k≤N)(σ:Equiv.Perm (Fin N))(pick:Fin k→Bool→Fin 3)
    (off:∀b,C (directed (ring fit σ) b (false,pick b false))≠C (directed (ring fit σ) b (true,pick b true))):
    ∀b c,∃h i,label (ring fit σ) C b h i=c:=by
  intro b c
  let l:=label (ring fit σ) C b false (pick b false)
  let r:=label (ring fit σ) C b true (pick b true)
  have ne:l≠r:=off b
  by_cases eq:l=c
  · exact ⟨false,pick b false,eq⟩
  · have law:∀l r c:Bool,l≠r → l≠c → r=c:=by decide
    exact ⟨true,pick b true,law l r c ne eq⟩

def Good (j:ℕ):Prop:=
  ∃(L:Index (quota N)→Side C false)(R:Index (quota N)→Side C true),
    Function.Injective L ∧ Function.Injective R ∧
    (bitTable C root copy j L R).det=1 ∧ (bitTable C root copy j L R).rank=2^quota N

theorem by_counts {j:ℕ}{L:Index (quota N)→Side C false}{R:Index (quota N)→Side C true}{labels:Fin (quota N)→Colors}
    (both:∀b c,∃h i,labels b h i=c)
    (counts:∀x y,value root copy (fill C (L x) (R y)) .soft=multiplier j*∏b,number (labels b) (x b) (y b)):
    Good C root copy j:=by
  have det:=from_counts C root copy j L R labels both counts
  obtain ⟨il,ir,rk⟩:=proper C root copy j L R det
  exact ⟨L,R,il,ir,det,rk⟩

theorem zero_bit (large:2≤N)(bal:Balanced C):Good C root copy 0:=by
  obtain ⟨fit,σ,pick,off⟩:=PermissionBalancedFour.original C bal
  let S:=ring fit σ
  apply by_counts C root copy (L:=sideBits S C false) (R:=sideBits S C true) (mixed C fit σ pick off)
  intro x y
  rw [onPhysical S C root copy .soft x y large,PermissionFourPhysical.soft S C root copy x y large,
    show multiplier 0=1 by rfl,one_mul]

theorem positive (large:2≤N)(bal:Balanced C)(j:ℕ)(pos:1≤j)
    (room:j+2+4*ones j≤N-4*quota N):Good C root copy j:=by
  obtain ⟨fitN,σ,pick,off⟩:=PermissionBalancedFour.original C bal
  let B:=fixed j (ones j)
  have sz:size B=j+2+4*ones j:=fixed_size ..
  have price:paths B=multiplier j:=fixed_paths j (ones j) pos
  have room':size B+4*quota N≤N:=by omega
  let labels:=label (ring fitN σ) C
  have both:∀b c,∃h i,labels b h i=c:=mixed C fitN σ pick off
  cases rest:N-size B with
  | zero=>
    have empty:quota N=0:=by omega
    have sizeN:size B=N:=by omega
    let e:=Fintype.equivFinOfCardEq (α:=B.V) sizeN
    let v:=PermissionHighWiring.bits B e
    let row (_:Index (quota N))(p:{u:CopyCuts.Edge N//C u.val=false}):Bool:=v p.val
    let col (_:Index (quota N))(p:{u:CopyCuts.Edge N//C u.val=true}):Bool:=v p.val
    apply by_counts C root copy (L:=row) (R:=col) both
    intro x y
    have fillEq:fill C (row x) (col y)=v:=by funext p;unfold fill;split <;> rfl
    have no {k:ℕ}(eq:k=0)(w:Fin k→ℕ):∏i,w i=1:=by subst k;simp
    rw [fillEq,no empty, Nat.mul_one]
    exact (PermissionHighWiring.count B e root copy large).trans price
  | succ n=>
    have fit:4*quota N≤n+1:=by omega
    have total:n+1+size B=N:=by omega
    let e:=layout B total σ
    apply by_counts C root copy (L:=half fit B e C false) (R:=half fit B e C true) both
    intro x y
    rw [PermissionHighGrid.original fit B e C root copy large x y,price]
    rfl

theorem original (large:2≤N)(bal:Balanced C)(j:ℕ)(room:j=0 ∨ j+2+4*ones j≤N-4*quota N):
    Good C root copy j:=by
  by_cases z:j=0
  · subst j;exact zero_bit C root copy large bal
  · exact positive C root copy large bal j (by omega) (room.resolve_left z)

#print axioms zero_bit
#print axioms positive
#print axioms original
end
end Paper7.PermissionHighMinor
