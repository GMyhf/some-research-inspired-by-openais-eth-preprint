import Paper7.AlgebraGroupDeformation

/-! The new child has one right vertex per physical packet. Its table is
the targeted coefficient times the powers of every locally sourced
measurement in the same packet. No old-table value appears in this table. -/

namespace Paper7.NativeTiles

open NativePackets NativePacketSum Finset MvPolynomial
open scoped BigOperators

variable {a B d r : ℕ} {P : Layout a B} (L : TileMap P d r)
variable {K R : Type} [Field K] [CharZero K] [CommRing R]

noncomputable def sourced (φ : K→+*R) (β : Pick (Modes L) M) (p : Fin B) (g : Fin r) (x : Bits L g) :=
  ∏t:Fin r,localProduct (source L (p,t)) (fun m y=>φ (modeValue L (p,t) m y)^((β (p,t)).val m)) g x

noncomputable def packet (φ : K→+*R) (W : MatrixEntry P K) (β : Pick (Modes L) M) (p : Fin B) (g : Fin r) (x : Bits L g) :=
  coeff (β (p,g)).val (mappedRow L φ W (p,g) x)*sourced L φ β p g x

omit [CharZero K] in
theorem child_packets (φ : K→+*R) (W : MatrixEntry P K) (A : (g:Fin r)→RowBits L g→R)
    (D : (g:Fin r)→ColBits L g→R) (β : Pick (Modes L) (wires P)) (g : Fin r) :
    childValue L φ W A D β g=∑x:Bits L g,inherited L A D g x*∏p,packet L φ W β p g x := by
  classical
  unfold childValue child
  apply sum_congr rfl; intro x _
  simp only [packet,prod_mul_distrib,←mul_assoc]
  congr 1
  · congr 1
    unfold localProduct
    rw [Fintype.prod_prod_type]
    apply prod_congr rfl; intro p _
    rw [prod_eq_single g]
    · simp
    · intro t _ ht; exact dif_neg ht
    · simp
  · unfold localProduct sourced
    rw [Fintype.prod_sigma,Fintype.prod_prod_type]
    rfl

omit [CharZero K] in
private theorem row_agrees (W : MatrixEntry P K) (p : Fin B) (g : Fin r) (x y : Bits L g)
    (lr : ∀i,x.1 p i=y.1 p i) (lc : ∀b j,x.2 p b j=y.2 p b j) :
    rowPoly L W (p,g) x=rowPoly L W (p,g) y := by
  unfold rowPoly; apply prod_congr rfl; intro i _
  simp only [lr]
  congr 2
  unfold localForm; apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro j _; rw [lc]

omit [CharZero K] in
theorem packet_local (φ : K→+*R) (W : MatrixEntry P K) (β : Pick (Modes L) M) (p : Fin B) (g : Fin r) (x y : Bits L g)
    (lr : ∀i,x.1 p i=y.1 p i) (lc : ∀b j,x.2 p b j=y.2 p b j) :
    packet L φ W β p g x=packet L φ W β p g y := by
  rw [packet,packet,mappedRow,mappedRow,row_agrees L W p g x y lr lc]
  congr 1
  unfold sourced localProduct
  apply prod_congr rfl; intro t _
  apply prod_congr rfl; intro m _
  split
  · rename_i he
    obtain ⟨⟨g',h⟩,b,j⟩ := m
    change g'=g at he; subst g'
    apply congrArg (fun v:K => (φ v)^_) 
    unfold modeValue NativeExactTile.measurement
    apply sum_congr rfl; intro u _
    change _ * _ = _ * _
    congr 2
    exact congrArg (fun c : Bool => if c then (1:K) else 0) (lc b u)
  · rfl

#print axioms child_packets
#print axioms packet_local

end Paper7.NativeTiles
