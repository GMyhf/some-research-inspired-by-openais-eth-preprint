import Paper7.QuantumPaddingCircuit
import Paper7.NativeBinaryIntegerCodec
import Paper7.ReductionPowerBudgets

/-! An explicit finite alphabet format for the original circuit:
unary wire header, both full boundary words, and compact MSB gate
records. Each gate owns four opcode bits and two wire fields. -/
namespace Paper7.QuantumCircuitFile
open QuantumGates QuantumCircuit QuantumFrontier QuantumPadding
open CircuitLanguages.Preparation Filter
def singleTag:Single→ℕ | .H=>0 | .T=>1 | .Tdg=>2 | .S=>3 | .Sdg=>4 | .X=>5 | .Z=>6
def doubleTag:Double→ℕ | .CNOT=>7 | .CZ=>8 | .CS=>9 | .SWAP=>10 | .CH=>11
def field (w x:ℕ):List Bool:=(BitStream.low w x []).reverse
def record {n:ℕ} (g:Gate n):List Bool:=match g with
  | .single i a=>field 4 (singleTag a)++field n.size i.val++field n.size 0
  | .double i j _ a=>field 4 (doubleTag a)++field n.size i.val++field n.size j.val
def write (gs:List (Gate n)) (x y:Basis n):List Bool:=
  List.replicate n true++[false]++List.ofFn x++List.ofFn y++gs.flatMap record
theorem field_len (w a:ℕ):(field w a).length=w:=by simp [field,BitStream.low_length]
theorem record_len (g:Gate n):(record g).length=4+2*n.size:=by cases g <;>simp [record,field_len] <;>omega
theorem length_ (gs:List (Gate n)) (x y:Basis n):(write gs x y).length=3*n+1+gs.length*(4+2*n.size):=by
  have r:(gs.flatMap record).length=gs.length*(4+2*n.size):=by
    induction gs with | nil=>simp | cons g gs ih=>simp [List.flatMap_cons,record_len,ih,Nat.succ_mul];omega
  simp [write,r];omega
def padded (j:ℕ):List Bool:=write (gates j) (ground _) (ground _)
theorem actual (j:ℕ): (padded j).length=3*(2*j+1)+1+(j+3)*(4+2*(2*j+1).size):=by
  rw [padded,length_];simp [gates,firstGates,extra,Nat.add_comm];omega
theorem bits_ (j:ℕ) (one:1≤j):(padded j).length≤64*j*(j+2).size:=by
  have m:=Nat.size_le.mp (le_refl (j+2).size)
  have k:1≤(j+2).size:=Nat.size_pos.mpr (by omega)
  have off:(2*j+1).size≤(j+2).size+1:=Nat.size_le.mpr (by rw [pow_succ];omega)
  rw [actual]
  have h:=Nat.mul_le_mul_left (j+3) (show 4+2*(2*j+1).size≤4+2*((j+2).size+1) by omega)
  nlinarith [Nat.mul_le_mul_left j k,Nat.mul_le_mul_right (j+2).size one]
theorem eventually_small:∀ᶠj:ℕ in atTop,Real.log ((padded j).length:ℝ)≤(j:ℝ)^(9/10:ℝ):=by
  have logs:=(isLittleO_log_rpow_atTop (show (0:ℝ)<9/10 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 192,logs.bound (show (0:ℝ)<1/3 by norm_num)] with j big small
  have jp:0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  have b_:=bits_ j (by omega)
  have s_:(j+2).size≤j+2:=Nat.size_le.mpr Nat.lt_two_pow_self
  have l:(padded j).length≤j^3:=b_.trans ((Nat.mul_le_mul_left _ s_).trans (by
    nlinarith [Nat.mul_le_mul_left j (show 192≤j by omega),Nat.mul_le_mul_left (j*j) big]))
  have pos:0<(padded j).length:=by rw [actual];omega
  have order:=Real.log_le_log (by exact_mod_cast pos:0<((padded j).length:ℝ)) (by exact_mod_cast l:((padded j).length:ℝ)≤(j:ℝ)^3)
  rw [Real.log_pow] at order
  change ‖Real.log (j:ℝ)‖≤1/3*‖(j:ℝ)^(9/10:ℝ)‖ at small
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤j by omega))),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg jp.le _)] at small
  norm_num at order small;linarith
#print axioms bits_
#print axioms eventually_small
end Paper7.QuantumCircuitFile
