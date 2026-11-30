import TrackedLocalCall

/-! Exact signed scalar port reply, calculated from the original mask bits.
The minus one word is the canonical p-bit all-ones residue, not an
unbounded signed integer supplied to the caller. -/
noncomputable section
namespace SharpETH.Compact.TinySign
open Paper7 Polynomial
open scoped Polynomial
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation
open PermissionCoordinateInput CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem false_count : Prints id (fun bs => tally (bs.count false)) := by
  refine (substitute id (fun b => if b then [] else [true])).congr ?_
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [id_eq,tally] at ih
    cases b <;> simp [tally,ih,List.replicate_succ]

def evenPlan : Plan 1 :=
  .guard_ (.ex (source.size.plus (.constant 1))
    (.pure_ (.eq ((Term.constant 2).times index) source.size.up))) (put (fixed true))

theorem even_bits : Prints id (fun bs => if Even bs.length then [true] else []) := by
  classical
  apply primitive _ _ evenPlan
  intro bs
  let v : Fin 1→ℕ := fun _ => bs.length
  let n := bs.length
  have e : (show Rel 1 from .ex (source.size.plus (.constant 1))
    (.pure_ (.eq ((Term.constant 2).times index) source.size.up))).holds
      v (memory bs) (n+1) ↔ Even n := by
    change (∃ i<n+1, ((Term.constant 2).times index).eval (extend v i) =
      source.size.up.eval (extend v i)) ↔ Even n
    simp only [Term.times_value,Term.lifted,index_value]
    change (∃ i<n+1, 2*i=n) ↔ Even n
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega⟩
    · rintro ⟨i, hi⟩
      exact ⟨i,by omega,by omega⟩
  change text_ (n+1) (memory bs) (n+1) evenPlan v = _
  unfold evenPlan
  rw [text_,e]
  split
  · rw [one_]
    simp [NativePhysicalSlots.Stream.fixed_]
  · rfl

theorem sign_flag : Prints id (fun bs => if Even (bs.count false) then [true] else []) := by
  apply (false_count.then_ (even_bits.reindex (fun bs : List Bool => tally (bs.count false)))).congr
  intro bs
  simp [tally]

private theorem zeros : Prints id (fun w : List Bool => List.replicate w.length false) := by
  apply primitive _ _ (many source.size false)
  intro w
  exact many_ _ _ _ _ _ _ (Nat.le_succ w.length)

private theorem bits_zero (p : ℕ) : lowBits p 0 = List.replicate p false := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [lowBits,List.replicate_succ] using congrArg (List.cons false) ih

private theorem bits_ones (p : ℕ) : lowBits p (2^p-1) = List.replicate p true := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have a : 0<2^p := Nat.two_pow_pos _
    have md : (2^(p+1)-1)%2=1 := by rw [pow_succ]; omega
    have dv : (2^(p+1)-1)/2=2^p-1 := by rw [pow_succ]; omega
    rw [lowBits,md,dv,ih,List.replicate_succ]
    rfl

private theorem encode_zero (p : ℕ) :
    NativeBinary.encode p (0 : Coeff p) = List.replicate p false := by
  rw [NativeBinary.encode,ZMod.val_zero,NativeBinary.low_digits,←lowBits_matches_native,bits_zero]

private theorem encode_neg_one (p : ℕ) :
    NativeBinary.encode p (-1 : Coeff p) = List.replicate p true := by
  have eq : ((2^p-1:ℕ) : Coeff p) = -1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow,ZMod.natCast_self,zero_sub,Nat.cast_one]
  rw [←eq,NativeBinary.encode,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := Nat.two_pow_pos p; omega),
    NativeBinary.low_digits,←lowBits_matches_native,bits_ones]

private def posWord (p : ℕ) : List Bool :=
  if p=0 then [] else true :: List.replicate (p-1) false

private theorem encode_one (p : ℕ) : NativeBinary.encode p (1 : Coeff p) = posWord p := by
  cases p with
  | zero => rfl
  | succ p =>
    have eq : (1:ℕ)<2^(p+1) := by
      rw [pow_succ]; have := Nat.two_pow_pos p; omega
    rw [show (1:Coeff (p+1))=(1:ℕ) by simp,NativeBinary.encode,ZMod.val_natCast,
      Nat.mod_eq_of_lt eq, NativeBinary.low_digits,←lowBits_matches_native,lowBits,posWord]
    simp [bits_zero]

def scalar (p ell : ℕ) (c : Coeff p) : Jet p ell := takeJet p ell (Polynomial.C c)

theorem scalar_words (p ell : ℕ) (c : Coeff p) :
    words p ell (finiteReads p ell (scalar p ell c)) =
      if ell = 0 then [] else NativeBinary.encode p c ++ List.replicate ((ell-1)*p) false := by
  cases ell with
  | zero => rfl
  | succ ell =>
    have coeff (j : ℕ) (hj : j < ell+1) :
        finiteReads p (ell+1) (scalar p (ell+1) c) j = if j=0 then c else 0 := by
      rw [finiteReads,dif_pos hj,scalar,read_take,coeff_C]
    unfold words
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,if_neg (Nat.succ_ne_zero _)]
    have aux : (List.range ell).flatMap (fun i =>
        NativeBinary.encode p (finiteReads p (ell+1) (scalar p (ell+1) c) i.succ)) =
        List.replicate (ell*p) false := by
      have h := List.flatMap_congr (l := List.range ell)
        (f := fun i => NativeBinary.encode p (finiteReads p (ell+1) (scalar p (ell+1) c) i.succ))
        (g := fun _ => List.replicate p false) (fun i hi => by
          dsimp only
          rw [coeff _ (Nat.succ_lt_succ (List.mem_range.mp hi)),if_neg (Nat.succ_ne_zero _),encode_zero])
      rw [h]
      clear coeff h
      induction ell with
      | zero => simp
      | succ q ih =>
        rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul,List.replicate_add]
    rw [coeff 0 (Nat.succ_pos _),if_pos rfl]
    exact congrArg (List.append (NativeBinary.encode p c)) aux

structure Data where
  p : ℕ
  ell : ℕ
  mask : List Bool

def Data.source (a : Data) := pair (tally a.p) (pair (tally a.ell) a.mask)
def Data.out (a : Data) := words a.p a.ell
  (finiteReads a.p a.ell ((-1:Jet a.p a.ell)^(a.mask.count false)))

theorem literal_sign : Prints Data.source Data.out := by
  let src := copy Data.source
  let pp := src.first
  let cutoff := src.second.first
  let raw := src.second.second
  let f := raw.then_ (sign_flag.reindex Data.mask)
  let dims : Data → Fin 2 → ℕ := fun a => ![a.p,a.ell]
  have fields (j:Fin 2) : Prints Data.source (fun a=>tally (dims a j)) := by
    fin_cases j
    · exact pp
    · exact cutoff
  have rest : Prints Data.source (fun a => tally ((a.ell-1)*a.p)) :=
    (term Data.source (by decide:2≤252) dims fields
      ((Term.var 1 |>.minus (.constant 1)).times (.var 0))).congr
      (fun a => congrArg tally (by rw [Term.times_value]; rfl))
  have tail := rest.then_ (zeros.reindex (fun a:Data => tally ((a.ell-1)*a.p)))
  have oneGap : Prints Data.source (fun a => tally (a.p-1)) :=
    term Data.source (by decide:2≤252) dims fields ((Term.var 0).minus (.constant 1))
  have oneZeros := oneGap.then_ (zeros.reindex (fun a:Data => tally (a.p-1)))
  have positive := pp.ifEmpty (constant Data.source []) (oneZeros.tag true)
  have unit := f.ifEmpty pp positive
  have all := cutoff.ifEmpty (constant Data.source []) (unit.append tail)
  apply all.congr
  intro a
  have c : ((-1:Jet a.p a.ell)^(a.mask.count false)) =
      scalar a.p a.ell (if Even (a.mask.count false) then 1 else -1) := by
    rw [neg_one_pow_eq_ite]
    unfold scalar
    split <;> simp
  rw [Data.out,c,scalar_words]
  by_cases he : a.ell=0
  · simp [tally,he]
  by_cases hp : a.p=0
  · by_cases ev : Even (a.mask.count false)
    · simp [tally,he,hp,ev,encode_one,posWord]
    · simp [tally,he,hp,ev,encode_neg_one]
  by_cases ev : Even (a.mask.count false)
  · simp [tally,he,hp,ev,encode_one,posWord,Function.comp_apply]
  · simp [tally,he,ev,encode_neg_one,Function.comp_apply]

#print axioms false_count
#print axioms even_bits
#print axioms sign_flag
#print axioms scalar_words
#print axioms literal_sign
end SharpETH.Compact.TinySign