import Paper7.QuantumCoordinateWidthFile
import Paper7.NativeBivariateEvaluateFile
import Paper7.NativeRadixDigits

/-! The integer specialization accepts every public binary radix exponent,
including small ones. Its output precision is computed from the actual
local word width and exponent and suffices for the exact signed result. -/
noncomputable section
namespace Paper7.QuantumKernelRadix
open NativeBinary NativeMonicHorner NativeComplexity.IntegerWeightCode NativeDfsControl.Files
open QuantumKernelRequest QuantumKernelNative QuantumLocalArchive
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Local (s:Bool) where
  q:Query s
  b:ℕ
def Local.file (u:Local s):=pair (tally u.b) u.q.source
def k0 (u:Local s):=2*length u.q.i+4
def k (u:Local s):=4*(u.b+(k0 u+1)+1)
def scalar (u:Local s):=evalDigits ((2^u.b:ℕ):ℤ) ((List.range 4).map (extension (coordinate s u.q)))
def arr (u:Local s) (_:ℕ) (j:ℕ):=extension (coordinate s u.q) j
theorem range_bound (base cap:ℕ) (bc:base≤cap) (xs:List ℤ) (bound:∀a∈xs,2*a.natAbs<cap):
    2*(evalDigits (base:ℤ) xs).natAbs<cap^xs.length:=by
  induction xs with
  | nil=>simp [evalDigits]
  | cons x xs ih=>
    have head:=bound x (by simp)
    have tail_:=ih (fun a ha=>bound a (List.mem_cons_of_mem x ha))
    let z:=evalDigits (base:ℤ) xs
    have triangle:=Int.natAbs_add_le x ((base:ℤ)*z)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have bigger:=Nat.mul_le_mul_right z.natAbs bc
    have step_:cap*(2*z.natAbs+1)≤cap*cap^xs.length:=Nat.mul_le_mul_left cap tail_
    change 2*(x+(base:ℤ)*z).natAbs<cap^(xs.length+1)
    rw [pow_succ];nlinarith
theorem oldWidth (u:Local s):k0 u+1=QuantumMatrixPass.width (length u.q.i):=by unfold k0 QuantumMatrixPass.width;omega
theorem old_small (u:Local s) (j:Fin 4):(coordinate s u.q j).natAbs<2^(k0 u):=by
  have h:=fits s u.q j;rw [←oldWidth u,pow_succ] at h;omega
theorem small (u:Local s):(scalar u).natAbs<2^(k u):=by
  let h:=u.b+(k0 u+1)+1;let xs:=(List.range 4).map (extension (coordinate s u.q))
  have bc:2^u.b≤2^h:=Nat.pow_le_pow_right (by decide) (by dsimp [h];omega)
  have bound (z:ℤ) (hz:z∈xs):2*z.natAbs<2^h:=by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    have idx:j<4:=List.mem_range.mp hj
    have f:=fits s u.q ⟨j,idx⟩;rw [←oldWidth u] at f
    rw [extension,dif_pos idx];exact f.trans_le (Nat.pow_le_pow_right (by decide) (by unfold h;omega))
  have z:=range_bound _ _ bc xs bound
  have size:xs.length=4:=by simp [xs]
  rw [size,←pow_mul,Nat.mul_comm h 4] at z;exact (Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt z
theorem evaluation (u:Local s):NativeBivariateEvaluate.value u.b 1 4 1 (arr u)=scalar u:=by
  simp [NativeBivariateEvaluate.value,show List.range 1=[0] from rfl,evalDigits,scalar];rfl
theorem raw4 (k:ℕ) (c:Fin 4→ℤ):coefficients (k+1) 3 c=NativeBivariateEvaluate.rawFile k 4 1 (fun _ j=>extension c j):=by
  unfold coefficients NativeBivariateEvaluate.rawFile NativeMoment.blocks
  change (List.range 4).flatMap _=(List.range 4).flatMap _
  apply List.flatMap_congr;intro j hj;simp only [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
theorem bytes (u:Local s):coefficients (k u+1) 3 (coordinate s u.q)=NativeBivariateEvaluate.rawFile (k u) 4 1 (arr u):=raw4 _ _
theorem params (s:Bool):Prints (Local.file (s:=s)) (fun u=>tally (k0 u)) ∧ Prints (Local.file (s:=s)) (fun u=>tally (k u)):=by
  let src:=Local.file (s:=s);let plain:=(copy src).second
  have L:Prints src (fun u=>tally (length u.q.i)):=plain.then_ (((prepared_files s).2 0).reindex Local.q)
  have old:Prints src (fun u=>tally (k0 u)):=(L.tallyTimes 2).tallyAdd (constant src (tally 4))
  have w:=old.tallyAdd (constant src (tally 1))
  exact ⟨old,(((copy src).first.tallyAdd w).tallyAdd (constant src (tally 1)) |>.tallyTimes 4)⟩
theorem returned (s:Bool):Prints (Local.file (s:=s)) (fun u=>NativeBivariateEvaluate.resultFile (k u) (scalar u)):=by
  let src:=Local.file (s:=s);let source:=copy src;let q:=Local.q (s:=s)
  have raw:Prints src (fun u=>coefficients (k0 u+1) 3 (coordinate s u.q)):=
    (source.second.then_ ((QuantumKernelNative.original s).reindex q)).congr (fun u=>by rw [oldWidth];rfl)
  have ps:=params s;let width:=ps.2.tallyAdd (constant src (tally 1))
  have stretched:=QuantumCoordinateWidth.computed src k0 (fun u=>k u+1) (fun u=>coordinate s u.q) ps.1 width raw old_small
  let v:=fun u:Local s=>NativeBivariateEvaluate.params u.b 1 4 1 (k u)
  have p (j:Fin 5):Prints src (fun u=>tally (v u j)):=by
    fin_cases j;exact source.first;exact constant src (tally 1);exact constant src (tally 4);exact constant src (tally 1);exact ps.2
  have actual:=frame src (by decide:5≤252) v _ p (stretched.congr bytes)
  obtain ⟨D,o,f,A,e,clock,r⟩:=NativeBivariateEvaluate.ordinary
  apply actual.raw clock;intro u
  have z:=r u.b 1 4 1 (k u) (arr u) (by rw [evaluation];exact small u)
  rwa [evaluation] at z
#print axioms returned
end Paper7.QuantumKernelRadix
end
