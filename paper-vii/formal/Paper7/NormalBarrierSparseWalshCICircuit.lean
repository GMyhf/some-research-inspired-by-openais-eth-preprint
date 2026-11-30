import Paper7.NormalBarrierSparseWalshCIPadding
import Paper7.NormalBarrierSparseWalshCIHidden
import Paper7.NormalBarrierSparseWalshCIPrecision
import Paper7.NormalBarrierBalancedWitnessCircuit
import Paper7.CircuitEncodingFields

/-! Complete integer input/output interface of the sparse recovery
theorem on an original Boolean gate circuit. The sign and magnitude
are written in an explicit fixed-width code, whose decoder is proved. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery CircuitEncoding
open scoped Classical BigOperators

def signed (n : ℕ) (z : ℤ) : List Bool := decide (z<0)::Code.field (n+1) z.natAbs
def parseSigned (n : ℕ) : List Bool→Option (ℤ×List Bool)
  | []=>none
  | sign::data=> do
    let (m,rest)←Code.readNumber (n+1) data
    return (if sign then -(m:ℤ) else (m:ℤ),rest)

theorem signed_length (n : ℕ) (z : ℤ) : (signed n z).length=n+2 := by simp [signed,Code.field_length]
theorem signed_roundtrip (n : ℕ) (z : ℤ) (h : |z|≤(2:ℤ)^n) (rest : List Bool) :
    parseSigned n (signed n z++rest)=some (z,rest) := by
  have lo : (z.natAbs:ℤ)≤(2:ℤ)^n := by simpa only [Int.natCast_natAbs] using h
  have cap : z.natAbs≤2^n := by exact_mod_cast lo
  have strict : z.natAbs<2^(n+1) := by rw [pow_succ];have:=Nat.two_pow_pos n;omega
  simp only [signed,List.cons_append,parseSigned,Code.read_field _ _ strict,
    Option.pure_def,decide_eq_true_eq]
  by_cases neg:z<0
  · simp [neg,abs_of_neg neg]
  · simp [neg,abs_of_nonneg (by omega : 0≤z)]

def predicate (c : Circuit (Fin w)) (x : X w) := c.eval ((BalancedWitness.wordField w).symm x)
def originalBits (w : ℕ) (x : X (prepare w).width) := (BalancedWitness.wordField w).symm ((prepare w).project x)
def target (c : Circuit (Fin w)) := walsh (extended (predicate c))
def oracle (c : Circuit (Fin w)) := query (extended (predicate c))

theorem point (c : Circuit (Fin w)) (x : X (prepare w).width) :
    oracle c x=if c.eval (originalBits w x) then (2:ℤ)^((prepare w).width/2) else 0 := by
  unfold oracle query extended indicator originalBits predicate
  simp only [Function.comp_apply];split <;> simp

theorem accepting (c : Circuit (Fin w)) :
    accepted (predicate c)=accepted c.eval :=
  Equiv.sum_comp (BalancedWitness.wordField w).symm (fun b=>if c.eval b then (1:ℕ) else 0)

theorem zero_readout (c : Circuit (Fin w)) :
    target c 0/(2:ℤ)^((prepare w).width-w)=(accepted c.eval:ℤ) :=
  (divide_count (predicate c)).trans (congrArg Int.ofNat (accepting c))

theorem bits (c : Circuit (Fin w)) (x : X (prepare w).width) (rest : List Bool) :
    (signed (prepare w).width (target c x)).length≤w+3 ∧
    (signed (prepare w).width (oracle c x)).length≤w+3 ∧
    parseSigned (prepare w).width (signed (prepare w).width (target c x)++rest)=some (target c x,rest) ∧
    parseSigned (prepare w).width (signed (prepare w).width (oracle c x)++rest)=some (oracle c x,rest) := by
  have wle:=(prepared (predicate c)).2.2.1
  rw [signed_length,signed_length]
  refine ⟨by omega,by omega,signed_roundtrip _ _ (walsh_bound _ _) _,signed_roundtrip _ _ ?_ _⟩
  exact (query_bound _ x).trans (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self ..))

theorem interface (c : Circuit (Fin w)) :
    Even (prepare w).width ∧ w≤(prepare w).width ∧ (prepare w).width≤w+1 ∧
    (∀x,dht (fun v=>(target c v:ℝ)) x=(oracle c x:ℝ)) ∧
    (∀v,dht (fun x=>(oracle c x:ℝ)) v=(target c v:ℝ)) ∧
    (support (extended (predicate c))).card=(TraceSlices.spectrum (predicate c)).card ∧
    target c 0/(2:ℤ)^((prepare w).width-w)=(accepted c.eval:ℤ) := by
  have p:=prepared (predicate c)
  exact ⟨p.1,p.2.1,p.2.2.1,query_is_transform _ p.1,transform_query _ p.1,prepared_card _,zero_readout c⟩

theorem rounded_recovery (c : Circuit (Fin w)) (y : X (prepare w).width→ℝ) (s : ℕ)
    (sparse : (TraceSlices.spectrum (predicate c)).card≤s) (K ν : ℝ) (Kpos : 0≤K) (νpos : 0≤ν)
    (precision : ν≤1/(4*(2:ℝ)^(prepare w).width*(2:ℝ)^(prepare w).width))
    (estimate : error y (target c)≤K*(tail (target c) (support (extended (predicate c))):ℝ)+ν*mass (target c)) :
    (support (extended (predicate c))).card≤s ∧ rounded y=target c ∧
    rounded y 0/(2:ℤ)^((prepare w).width-w)=(accepted c.eval:ℤ) := by
  have L : 0<2^(prepare w).width:=Nat.two_pow_pos _
  have finite_ (i) : |target c i|≤((2^(prepare w).width:ℕ):ℤ) := by exact_mod_cast walsh_bound (extended (predicate c)) i
  have small : ν≤1/(4*(Fintype.card (X (prepare w).width):ℝ)*((2^(prepare w).width:ℕ):ℝ)) := by
    simpa only [card_cube,Nat.cast_pow,Nat.cast_ofNat] using precision
  have result_:=proposition23 (target c) y (support (extended (predicate c))) _ L finite_ K ν Kpos νpos small estimate
  have exact_:=result_.2 (tail_sparse _ _ (fun i h=>(member _ i).mpr h))
  exact ⟨(prepared_card _).le.trans sparse,exact_,by rw [exact_,zero_readout]⟩

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.interface
#print axioms Paper7.NormalBarrier.SparseWalshCI.bits
#print axioms Paper7.NormalBarrier.SparseWalshCI.rounded_recovery
