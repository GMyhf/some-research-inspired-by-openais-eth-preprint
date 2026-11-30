import Paper7.FourCloneMomentCNF
import Paper7.NativeMersenneBudgetSchedules

/-! Use the size n+m of the actual four-clone clause input, its
precision n+1 and its one-coefficient jet, with the original
ceiling-log Appendix D schedule. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork NativeMersenne.Budget NativePhysicalSlots.Packing PermissionSchedule
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V))
def inputSize:=Fintype.card (Column G)
def initialPrecision (V:Type) [Fintype V]:=Fintype.card (V×Fin 4)+1
theorem formula_size (regular:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool):inputSize G=
    Fintype.card (V×Fin 4)+(MainClonedCNF.formula G (MainClonedCNF.leftSlot G regular) (MainClonedCNF.rightSlot G regular) σ).length:=by
  have count (xs:List V):(xs.flatMap MainClonedCNF.cycle).length=4*xs.length:=by
    induction xs with
    | nil=>rfl
    | cons v vs ih=>simp only [List.flatMap_cons,List.length_append,ih,List.length_cons];change 4+_=4*_;omega
  simp only [inputSize,Column,Clause,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    MainClonedCNF.formula,List.length_append,List.length_map,Finset.length_toList,Finset.card_univ,Finset.card_attach,count]
  omega
theorem original_numbers (regular:∀v,GraphCutMoments.degree G v=3):
    2*inputSize G=21*Fintype.card V ∧ Fintype.card (Wire G)=24*Fintype.card V ∧ initialPrecision V=4*Fintype.card V+1:=by
  have graph:=GraphCutMoments.regular_edge_count G 3 regular
  refine ⟨?_,CNF.wire_count G regular,?_⟩
  · simp only [inputSize,Column,Clause,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe];omega
  · simp [initialPrecision,Nat.mul_comm]
theorem slots_number (a:ℕ):classes a=2^(12*a):=by
  change (2^6:ℕ)^a*(2^6)^a=_;rw [←pow_mul,←pow_add];congr 1;omega
theorem schedule (regular:∀v,GraphCutMoments.degree G v=3) (large:4≤appendixDepth (inputSize G)):
    let s:=inputSize G;let M:=Fintype.card (Wire G);let u:=appendixDepth s;let a:=2*u
    129024*(classes a)^2≤M ∧ 16*2^a*classes a≤M ∧ 64≤2^a ∧
    7*M+2^a*((2^a).log2+1)<width M u (initialPrecision V) ∧
    24*M*2^a≤width M u (initialPrecision V)*u ∧ NativePrinted.leafThreshold s (Nat.clog 2 s)<M:=by
  dsimp only
  let s:=inputSize G;let M:=Fintype.card (Wire G);let u:=appendixDepth s;let lam:=Nat.clog 2 s;let a:=2*u
  have h:u=lam/131072:=rfl;change 4≤u at large
  have pos:1<s:=by
    by_contra! low
    have v:=Nat.clog_mono_right 2 low;change lam≤Nat.clog 2 1 at v;rw [Nat.clog_one_right] at v;omega
  have grid:2^(lam-1)≤s:=(Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos).le
  have raw:=original_numbers G regular
  change 2*s=21*Fintype.card V ∧ M=24*Fintype.card V ∧ _ at raw
  have small:s<M:=by omega
  have pw (n:ℕ) (fit:n≤lam-1):2^n≤M:=((Nat.pow_le_pow_right (by decide:0<2) fit).trans grid).trans small.le
  have cap:129024*(classes a)^2≤M:=by
    apply (Nat.mul_le_mul_right ((classes a)^2) (by decide:129024≤2^17)).trans
    rw [slots_number,←pow_mul,←pow_add];apply pw;dsimp only [a];omega
  have axis:16*2^a*classes a≤M:=by
    change 2^4*2^a*classes a≤M;rw [slots_number,←pow_add,←pow_add];apply pw;dsimp only [a];omega
  have side_:64≤2^a:=Nat.pow_le_pow_right (by decide:0<2) (show 6≤a by dsimp only [a];omega)
  have L:2^a≤M:=pw a (by dsimp only [a];omega)
  have us:u≤M:=(Nat.le_of_lt (Nat.lt_two_pow_self)).trans (by
    exact (Nat.pow_le_pow_right (by decide:0<2) (show u≤a by dsimp only [a];omega)).trans L)
  have p0:initialPrecision V≤M:=by omega
  have precision_:24*M*2^a≤width M u (initialPrecision V)*u:=(precision M u (initialPrecision V) 1 large us (by simpa using p0)).1
  have work:7*M+2^a*((2^a).log2+1)<width M u (initialPrecision V):=by
    rw [Nat.log2_two_pow];have node:=Nat.mul_le_mul_right (a+1) L
    have a1:0<a:=by dsimp only [a];omega
    have mp:0<M:=by omega
    have mul:=Nat.mul_le_mul_left M (show 2≤a+1 by omega)
    change _ < initialPrecision V+8*NativeMesh.height M u*side u+8*M*(a+1)
    nlinarith only [node,mul,mp,Nat.zero_le (initialPrecision V),Nat.zero_le (8*NativeMesh.height M u*side u)]
  have sqrt_:0<lam.sqrt:=Nat.sqrt_pos.mpr (by omega)
  have leaf:NativePrinted.leafThreshold s lam≤s:=by
    change (s+lam.sqrt-1)/lam.sqrt≤s
    rw [Nat.div_le_iff_le_mul_add_pred sqrt_];have one:1≤lam.sqrt:=sqrt_
    have ge:s≤lam.sqrt*s:=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right s one
    omega
  exact ⟨cap,axis,side_,work,precision_,leaf.trans_lt small⟩
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.formula_size
#print axioms Paper7.FourCloneMoment.CNF.schedule
