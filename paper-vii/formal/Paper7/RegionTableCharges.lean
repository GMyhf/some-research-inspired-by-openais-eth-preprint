import Paper7.RegionTableStages
import Paper7.RegionHierarchyRate

namespace Paper7.RegionHierarchy.Tables
open ReductionCalls
open scoped BigOperators

def overhead (U:ℕ):ℕ:=16*(U+1)^2

theorem word_budget (U:ℕ) (a W:Fin n→ℕ) (v:Fin n) (small:a v≤U) (width:W v≤U):
    wordPrice U a W v+4*a v+3≤overhead U:=by
  have bits:=public_bits U
  have factor:2*(1+2*U.size+a v)+1≤6*U+7:=by omega
  have bound:=Nat.mul_le_mul width factor
  change W v*(2*(1+2*U.size+a v)+1)+4*a v+3≤16*(U+1)^2;nlinarith only [bound,small]

theorem record_charge {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v)
    (small:∀u,a u≤U) (width:∀u,W u≤U):
    recordTime U W P v x≤P.own v x+((queries P.answer (P.body v x)).length+1)*overhead U:=by
  let r:=P.body v x;let qs:=queries P.answer r;let K:=overhead U
  have bounds (j:Request D a v):wordPrice U a W j.dst+1≤K:=by have:=word_budget U a W j.dst (small _) (width _);change _≤overhead U;omega
  have reads:(qs.map (fun j=>wordPrice U a W j.dst+1)).sum≤qs.length*K:=bounded_sum qs _ K (fun j _=>bounds j)
  have last_:=word_budget U a W v (small _) (width _)
  change localWork P.answer r+(qs.map (fun j=>wordPrice U a W j.dst+1)).sum+wordPrice U a W v+(4*a v+1)+1≤localWork P.answer r+2*qs.length+(qs.length+1)*K
  change wordPrice U a W v+4*a v+3≤K at last_
  rw [Nat.add_mul qs.length 1 K,Nat.one_mul];omega

theorem charge_absorb (raw visits L R H:ℝ) (local_:raw≤R*(1+H)) (calls:visits≤R) (lr:1≤R) (lh:1≤H) (ll:1≤L):
    raw+(visits+1)*L≤4*R*L*H:=by
  have r:0≤R:=by linarith
  have l:0≤L:=by linarith
  have h:0≤H:=by linarith
  have private_:raw≤2*R*H:=local_.trans (by nlinarith only [mul_nonneg r (sub_nonneg.mpr lh)])
  have traffic:(visits+1)*L≤2*R*L:=mul_le_mul_of_nonneg_right (by linarith) l
  have a:2*R*H≤2*R*L*H:=by nlinarith only [mul_nonneg (mul_nonneg r h) (sub_nonneg.mpr ll)]
  have b:2*R*L≤2*R*L*H:=by nlinarith only [mul_nonneg (mul_nonneg r l) (sub_nonneg.mpr lh)]
  linarith only [private_,traffic,a,b]

noncomputable def maximum {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n):=
  largest (recordTime U W P v) (words a v)

theorem original_table {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S)
    (N:n≤U) (size:∀u,a u≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u)
    (large:2≤U) (d:ℕ) (c:ℝ) (nonneg:0≤c) (M δ height:Fin n→ℕ)
    (base:∀v x,(P.own v x:ℝ)≤((U:ℝ)^d*(2:ℝ)^(c*CircuitBlocks.fee (M v) (δ v)))*(1+(2:ℝ)^height v))
    (calls:∀v x,((queries P.answer (P.body v x)).length:ℝ)≤(U:ℝ)^d*(2:ℝ)^(c*CircuitBlocks.fee (M v) (δ v))):
    let m:=stages U W P n
    (∀v x,(load U W m.mem v x).1=P.evaluate v x) ∧
    (m.elapsed:ℝ)≤4*(U:ℝ)^d*(overhead U:ℝ)*∑v:Fin n,(2:ℝ)^((a v:ℝ)+height v+c*CircuitBlocks.fee (M v) (δ v)) ∧
    (∀v (x:Interface a v) j,2^(address U v x j).length≤8*(U+1)^2*(∑u:Fin n,2^a u)):=by
  let num:=maximum U W P
  obtain ⟨tables,time_⟩:=all_files U W P N ws width num (fun v x=>largest_dominates _ (word_mem a v x))
  let cost:=fun v=>c*CircuitBlocks.fee (M v) (δ v)
  have U1:1≤(U:ℝ):=by exact_mod_cast (show 1≤U by omega)
  have B1:1≤(overhead U:ℝ):=by exact_mod_cast (show 1≤overhead U by unfold overhead;nlinarith only [Nat.zero_le U])
  have bound (v:Fin n) (x:Interface a v):
      (recordTime U W P v x:ℝ)≤4*((U:ℝ)^d*(2:ℝ)^cost v)*(overhead U:ℝ)*(2:ℝ)^height v:=by
    have a0:0≤cost v:=mul_nonneg nonneg (CircuitBlocks.fee_nonneg ..)
    have cas: (recordTime U W P v x:ℝ)≤(P.own v x:ℝ)+(((queries P.answer (P.body v x)).length:ℝ)+1)*(overhead U:ℝ):=by exact_mod_cast record_charge U W P v x size ws
    exact cas.trans (charge_absorb _ _ _ _ _ (base v x) (calls v x) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ U1) (Real.one_le_rpow (by norm_num) a0)) (one_le_pow₀ (by norm_num)) B1)
  have maxFee (v:Fin n):(num v:ℝ)≤4*((U:ℝ)^d*(2:ℝ)^cost v)*(overhead U:ℝ)*(2:ℝ)^height v:=by
    by_cases pos:0<num v
    · obtain ⟨x,_,eq⟩:=largest_attained _ _ pos;change recordTime U W P v x=num v at eq;rw [←eq];exact bound v x
    · rw [show num v=0 by omega,Nat.cast_zero];positivity
  refine ⟨tables,?_,?_⟩
  · have tc:((stages U W P n).elapsed:ℝ)≤∑v:Fin n,(2:ℝ)^a v*(num v:ℝ):=by exact_mod_cast time_
    apply tc.trans;rw [Finset.mul_sum];apply Finset.sum_le_sum;intro v _
    apply (mul_le_mul_of_nonneg_left (maxFee v) (by positivity:(0:ℝ)≤2^a v)).trans_eq
    rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast]
    change _=4*(U:ℝ)^d*(overhead U:ℝ)*((2^a v*2^height v)*(2:ℝ)^cost v);ring
  · intro v x j
    have cap:2^a v≤∑u:Fin n,2^a u:=Finset.single_le_sum (fun u _=>Nat.zero_le (2^a u)) (Finset.mem_univ v)
    exact (address_cells U v x j).trans (Nat.mul_le_mul_left _ cap)

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.original_table

