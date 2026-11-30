import Paper7.FinitePrecisionBooleanPinAccumulator

/-! The measured central integer, the literal original CNF extension count,
and the middle-binomial rank refer to identical pairs of Boolean pin strings. -/
namespace Paper7.FinitePrecision.BooleanPin
open NativeBinary WordSimulation.MultiTape Interpreter Flat MaskRank CountCNF DefinitionalCNF
open scoped Matrix BigOperators Classical

def memory {r : ℕ} (x y : Finset (Fin r)) (i : ℤ) : Bool :=
  if h : i.toNat<r then decide (⟨i.toNat,h⟩∈x) else
    if h : i.toNat-r<r then decide (⟨i.toNat-r,h⟩∈y) else false

theorem pins {r : ℕ} (x y : Finset (Fin r)) (i : Fin r) :
    memory x y i.val=decide (i∈x) ∧ memory x y (r+i.val:ℕ)=decide (i∈y) := by
  have hi:=i.isLt
  constructor
  · simp [memory,hi]
  · change (if h : r+i.val<r then _ else if h : r+i.val-r<r then _ else _) = _
    simp [hi]
    have z (h) : (⟨((r:ℤ)+(i.val:ℤ)).toNat-r,h⟩ : Fin r)=i := by
      apply Fin.ext
      change r+i.val-r=i.val
      omega
    rw [z]

def countPins {r : ℕ} (x y : Finset (Fin r)) :=
  let w:=width r
  NativeJetBinaryPower.exponent (view (rows 0 (memory x y) (code r w r)) (base r w r) w).reverse

theorem counted {r : ℕ} (x y : Finset (Fin r)) : countPins x y=(x∩y).card :=
  (entire x y _ (fun i => (pins x y i).1) (fun i => (pins x y i).2)).1

theorem original {r P : ℕ} (positive : 0<P) (x y : Finset (Fin r)) :
    countPins x y=Nat.card {a // Holds (concrete (W:=r.size) (S:=P) (fun _ => 0)
      (Nat.lt_size_self r).le (bitsWord positive x) (bitsWord positive y)) a} := by
  rw [AtomicPins.pinned_cnf_count _ (fun _ => positive),AtomicPins.same_count,counted]
  symm
  have h (i : Fin r) : 2^(0:ℕ)*(bitsWord (P:=P) positive x i).val*(bitsWord (P:=P) positive y i).val=
      if i∈x∩y then 1 else 0 := by by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [bitsWord,hx,hy]
  simp only [DistributedBit.count,h,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

def bitTable (r j : ℕ) : Matrix (Finset (Fin r)) (Finset (Fin r)) (ZMod 2) :=
  fun x y => ((countPins x y).testBit j).toNat

theorem same_table (r j : ℕ) : bitTable r j=booleanTable r (2^j) := by
  ext x y
  change (((countPins x y).testBit j).toNat : ZMod 2)=_
  rw [counted]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_power_two_digit _ _).symm

theorem matched (j : ℕ) :
    let r:=2^(j+1)
    (bitTable r j).rank=r.choose (r/2) ∧ 2^r≤(r+1)*(bitTable r j).rank ∧
      (code r (width r) r).length≤7*r*Nat.clog 2 (r+1) ∧
      ∀x y : Finset (Fin r),countPins x y=Nat.card {a // Holds (concrete (W:=r.size) (S:=j+1)
        (fun _ => 0) (Nat.lt_size_self r).le (bitsWord (Nat.zero_lt_succ j) x) (bitsWord (Nat.zero_lt_succ j) y)) a} := by
  let r:=2^(j+1)
  have hr : 0<r := Nat.two_pow_pos _
  have hw : 0<width r := Nat.clog_pos (by decide) (by omega)
  have half : r/2=2^j := by dsimp [r];rw [pow_succ];omega
  have a : (bitTable r j).rank=r.choose (r/2) := by rw [same_table,boolean_rank,half]
  refine ⟨a,a ▸ middle r,?_,original (Nat.zero_lt_succ j)⟩
  change (code r (width r) r).length≤7*r*width r
  rw [cost]
  have left:=Nat.le_mul_of_pos_left (width r) hr
  have right:=Nat.le_mul_of_pos_right r hw
  nlinarith

end Paper7.FinitePrecision.BooleanPin
#print axioms Paper7.FinitePrecision.BooleanPin.matched
#print axioms Paper7.FinitePrecision.BooleanPin.original
