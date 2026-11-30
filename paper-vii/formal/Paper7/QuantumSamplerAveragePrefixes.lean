import Paper7.QuantumSamplerClockFailure

/-! Longer fair prefixes give exactly the same uniform law on their initial
coordinates. The missing mass is evaluated on the actual one-way controller. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumOneWay QuantumDyadic QuantumSampler QuantumOutputs QuantumCircuit
theorem avg_before (k d:ℕ) (f:List Bool→ℝ):
    avg (k+d) (fun w=>f (w.take k))=avg k f:=by
  induction k generalizing f with
  | zero=>simp [constant,at_zero]
  | succ k ih=>
    rw [Nat.succ_add,QuantumOneWay.next,QuantumOneWay.next]
    change (avg (k+d) (fun w=>f (false::w.take k))+avg (k+d) (fun w=>f (true::w.take k)))/2=_
    rw [ih (fun w=>f (false::w)),ih (fun w=>f (true::w))]
theorem avg_scale (k:ℕ) (r:ℝ) (f:List Bool→ℝ):avg k (fun w=>r*f w)=r*avg k f:=by
  induction k generalizing f with
  | zero=>simp only [at_zero]
  | succ k ih=>simp only [QuantumOneWay.next,ih];ring
theorem avg_local (k:ℕ) (f g:List Bool→ℝ) (h:∀w∈coins k,f w≤g w):avg k f≤avg k g:=by
  have cmp (xs:List (List Bool)) (point:∀a∈xs,f a≤g a): (xs.map f).sum≤(xs.map g).sum:=by
    induction xs with
    | nil=>rfl
    | cons b xs ih=>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (point _ List.mem_cons_self) (ih (fun x hx=>point x (List.mem_cons_of_mem _ hx)))
  exact div_le_div_of_nonneg_right (cmp _ h) (by positivity)
theorem early_bits (w:List Bool) (k:ℕ):covers (completion w) 0 (w.take k):=by
  apply covers_of_reads;intro j
  have lim:j.val<w.length:=j.isLt.trans_le (List.length_take_le' k w)
  simp [completion,List.getElem_take,List.getElem?_eq_getElem lim]
theorem short_tail (z:CircuitInput) (s m:ℕ) (room:z.n*s≤m):
    avg m (fun w=>miss (law z (w.take (z.n*s))))≤(z.n:ℝ)*(1/2:ℝ)^s:=by
  let k:=z.n*s
  have projection:=avg_before k (m-k) (fun w=>miss (law z w))
  have len:k+(m-k)=m:=by dsimp [k];omega
  rw [len] at projection;rw [projection]
  have orig (bs:List Bool):law z bs=run (source z.gs z.x) bs:=(QuantumOneWay.original z.gs z.x bs).2
  have pos:0<QuantumSurd.value (QuantumSampler.total (source z.gs z.x)):=by rw [orig_height];positivity
  simp only [orig]
  exact ((failure _ (positive_ z.gs z.x) pos s k (by rfl)).2).trans (min_le_right _ _)
#print axioms short_tail
end Paper7.QuantumSamplingBranch
end
