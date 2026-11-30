import Paper7.NewtonDenseWidths

/-! The mixed-radix loop precomputes every suffix product once, and extracts
both outputs of the actual binary restoring-divider at each coordinate. -/

namespace Paper7.DenseNewton.AddressArithmetic

open NativeBinary WordSimulation.MultiTape Interpreter Flat PermissionDivisionSweep
open scoped BigOperators

def readWord (w : ℕ) (s : BitStream.Tape) := ((BitStream.readLow w s).getD (0,[])).1

theorem read_low (w x : ℕ) (fits : x<2^w) : readWord w (BitStream.low w x [])=x := by
  simp [readWord,BitStream.low_inverse w x fits]

def quotientRemainder (w x y : ℕ) : Work (ℕ×ℕ) :=
  let state := divide w x y
  let q := readWord w (view state (qslot w (2*w) w) w)
  let h := readWord w (view state (rslot w (2*w) w) w)
  ⟨(q,h),(divRows w).length+4*w*(w+1)⟩

theorem qr (w x y : ℕ) (pos : 0<y) (fx : x<2^w) (fy : y<2^w) :
    (quotientRemainder w x y).value=(x/y,x%y) := by
  obtain ⟨q,h⟩ := divide_value w x y pos fx fy
  simp [quotientRemainder,q,h,read_low w _ ((Nat.div_le_self x y).trans_lt fx),
    read_low w _ ((Nat.mod_lt x pos).trans fy)]

def product (w x y : ℕ) : Work ℕ :=
  let memory0 := memory (PermissionDivisionMachine.data_ w x y)
  let v := view (rows 0 memory0 (mulRowsAt w)) (acc (2*w) w w) w
  ⟨readWord w v,(mulRowsAt w).length+3*w*(w+1)⟩

theorem product_value (w x y : ℕ) (fy : y<2^w) (fits : x*y<2^w) :
    (product w x y).value=x*y := by
  obtain ⟨ax,byv⟩ := PermissionDivisionMachine.source w x y
  rw [product]
  apply (congrArg (readWord w) (mul_value w w 0 w (2*w) (acc (2*w) w w+w)
    x y _ (by omega) (by omega) le_rfl fy ax byv)).trans
  exact read_low w (x*y) fits

def strides (w : ℕ) : List ℕ → Work (ℕ×List ℕ)
  | [] => ⟨(1,[]),0⟩
  | n::ns =>
    let tail := strides w ns
    let result := product w n tail.value.1
    ⟨(result.value,tail.value.1::tail.value.2),tail.operations+result.operations⟩

def desired : List ℕ → List ℕ
  | [] => []
  | _::ns => ns.prod::desired ns

theorem stride_data (w : ℕ) (ns : List ℕ) (pos : ∀ n∈ns,0<n) (fit : ns.prod<2^w) :
    (strides w ns).value=(ns.prod,desired ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have one := pos n (by simp)
    have tail := Nat.le_mul_of_pos_left ns.prod one
    have prev := ih (fun i h => pos i (by simp [h])) (tail.trans_lt fit)
    simp [strides,prev,desired,product_value w n ns.prod (tail.trans_lt fit) fit]

def decode (w : ℕ) : List ℕ → ℕ → Work (List ℕ)
  | [], _ => ⟨[],0⟩
  | d::ds, x =>
    let u := quotientRemainder w x d
    let tail := decode w ds u.value.2
    ⟨u.value.1::tail.value,u.operations+tail.operations⟩

def coordinates : (ns : List ℕ) → Point ns → List ℕ
  | [],_ => []
  | _::ns,k => k.1.val::coordinates ns k.2

private theorem positive_product (ns : List ℕ) (good : ∀ n∈ns,0<n) : 0<ns.prod := by
  induction ns with
  | nil => decide
  | cons k ks ih => exact Nat.mul_pos (good k (by simp)) (ih (fun j h => good j (by simp [h])))

theorem unrank (w : ℕ) (ns : List ℕ) (pos : ∀ n∈ns,0<n) (fit : ns.prod<2^w)
    (j : Fin ns.prod) :
    (decode w (strides w ns).value.2 j.val).value=coordinates ns ((linear ns).symm j) := by
  rw [stride_data w ns pos fit]
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hp := pos n (by simp)
    have htail (a : ℕ) (mem : a∈ns) := pos a (by simp [mem])
    have tn : 0<ns.prod := positive_product ns htail
    have tf : ns.prod<2^w := (Nat.le_mul_of_pos_left ns.prod hp).trans_lt fit
    let e := qr w j.val ns.prod tn (j.isLt.trans fit) tf
    change (decode w (ns.prod::desired ns) j.val).value=
      (j.val/ns.prod)::coordinates ns ((linear ns).symm j.modNat)
    simp only [decode,e]
    exact congrArg (List.cons (j.val/ns.prod)) (ih htail tf j.modNat)

theorem strides_cost (w : ℕ) (ns : List ℕ) :
    (strides w ns).operations = ns.length*((mulRowsAt w).length+3*w*(w+1)) := by
  induction ns with
  | nil => simp [strides]
  | cons n ns ih => simp [strides,product,ih,Nat.succ_mul]

theorem decode_cost (w x : ℕ) (ds : List ℕ) :
    (decode w ds x).operations=ds.length*((divRows w).length+4*w*(w+1)) := by
  induction ds generalizing x with
  | nil => simp [decode]
  | cons d ds ih => simp [decode,quotientRemainder,ih,Nat.succ_mul,Nat.add_comm]

end Paper7.DenseNewton.AddressArithmetic
#print axioms Paper7.DenseNewton.AddressArithmetic.unrank
#print axioms Paper7.DenseNewton.AddressArithmetic.strides_cost
#print axioms Paper7.DenseNewton.AddressArithmetic.decode_cost
