import Paper7.NormalBarrierSparseWalshCIWork
import Paper7.NormalBarrierSparseWalshCIPublicFamily

/-! Counted modulus construction and full seed-field scan for the
binary noncube. The field multiplier exposes its actual modular shifts
and additions; a row operation touches a linear number of bits. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier BinaryModulus QuotientRecovery.BinaryBasis Condenser

def first {I : Type*} (test : I→Job Bool) : List I→Job (Option I)
  | []=>(none,1)
  | i::xs=>
    let a:=test i
    if a.1 then (some i,a.2+1) else
      let r:=first test xs;(r.1,a.2+r.2+1)

theorem first_value {I : Type*} (test : I→Job Bool) (xs : List I) :
    (first test xs).1=xs.find? (fun i=>(test i).1) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>cases e:(test i).1 <;> simp [first,e,ih]

theorem first_work {I : Type*} (test : I→Job Bool) (xs : List I) (U : ℕ) (tc : ∀i,(test i).2≤U) :
    (first test xs).2≤1+xs.length*(U+1) := by
  induction xs with
  | nil=>simp [first]
  | cons i xs ih=>
    have ci:=tc i
    cases e:(test i).1 <;> simp only [first,e,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def mulJob (g x y : Row (d+1)) : Job (Row (d+1)) :=
  let v:=multiply g x y
  (v.1,(v.2.1+v.2.2+1)*(4*(d+1)+4))

def fieldCap (d : ℕ) := (2*d+1)*(4*d+4)

theorem mul_price (g x y : Row (d+1)) : (mulJob g x y).2≤fieldCap (d+1) := by
  obtain ⟨_,sh,ad⟩:=multiply_exact g x y
  simp only [mulJob,fieldCap,sh];apply Nat.mul_le_mul_right;omega

def cubeTest (g a x : Row (d+1)) :=
  let sq:=mulJob g x x
  let cb:=mulJob g sq.1 x
  (decide (cb.1=a),sq.2+cb.2+d+2)

def noncubeTest (g a : Row (d+1)) : Job Bool :=
  let x:=first (cubeTest g a) (words (d+1))
  (x.1.isNone,x.2+(d+2)*2^(d+1)+1)

def noncubeJob (g : Row (d+1)) : Job (Row (d+1)) :=
  let v:=first (noncubeTest g) (words (d+1))
  (v.1.getD (QuotientRecovery.BinaryBasis.packed 0),v.2+(d+2)*2^(d+1)+1)

theorem noncube_value (g : Row (d+1)) : (noncubeJob g).1=selectedWord g := by
  have check (a : Row (d+1)) : (noncubeTest g a).1=passed g a := by
    rw [noncubeTest,first_value,passed]
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isNone_iff_eq_none,List.find?_eq_none,List.all_eq_true,decide_eq_true_eq,cubeTest,mulJob,cubeWord]
  simp only [noncubeJob,first_value,check,selectedWord]

def cubeCap (d : ℕ):=2*fieldCap d+d+1
def noncubeCap (d : ℕ):=
  let q:=2^d
  let single:=1+q*(cubeCap d+1)+(d+1)*q+1
  1+q*(single+1)+(d+1)*q+1

theorem noncube_price (g : Row (d+1)) : (noncubeJob g).2≤noncubeCap (d+1) := by
  have cubed (a x : Row (d+1)) : (cubeTest g a x).2≤cubeCap (d+1) := by
    have p:=mul_price g x x;have q:=mul_price g (mulJob g x x).1 x
    simp only [cubeTest,cubeCap];omega
  have size:(words (d+1)).length=2^(d+1):=List.length_ofFn
  let q:=2^(d+1)
  let U:=1+q*(cubeCap (d+1)+1)+(d+2)*q+1
  have tested_ (a : Row (d+1)) : (noncubeTest g a).2≤U := by
    have one:=first_work (cubeTest g a) (words (d+1)) _ (cubed a)
    rw [size] at one
    exact Nat.add_le_add_right (Nat.add_le_add_right one _) 1
  have both:=first_work (noncubeTest g) (words (d+1)) _ tested_
  rw [size] at both
  exact Nat.add_le_add_right (Nat.add_le_add_right both _) 1

theorem modulus_price (d : ℕ) :
    (find d).work+(find d).calls≤(2^d)^2*((d+1)^2)+2^d := by
  obtain ⟨calls,work⟩:=search_cost d
  have pow_ : 2^(d/2)≤2^d:=Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)
  have half:d/2≤d+1:=(Nat.div_le_self ..).trans (Nat.le_succ _)
  have enlarge:=Nat.mul_le_mul_left (2^d) (Nat.mul_le_mul half (Nat.mul_le_mul_right (d+1) pow_))
  have exp : 2^d*((d+1)*(2^d*(d+1)))=(2^d)^2*(d+1)^2:=by ring
  exact Nat.add_le_add (work.trans (enlarge.trans_eq exp)) calls

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.noncube_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.modulus_price
