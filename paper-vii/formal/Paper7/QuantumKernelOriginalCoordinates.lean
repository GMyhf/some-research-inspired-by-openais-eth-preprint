import Paper7.QuantumKernelNativeQuery
import Paper7.QuantumDoubledOrderedPolynomial

/-! The indices and values returned by the ordinary machine are exactly
the original contraction's coefficients. Restore the full assignment
at the local row by the proved port locality of the actual graph. -/
noncomputable section
namespace Paper7.QuantumKernelNative
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumPolynomial
open QuantumKernelRequest QuantumLocalEntries QuantumKernelDispatch QuantumKernelLayout QuantumKernelPacked QuantumKernelRow QuantumLocalArchive
open NativeDfsLeaf NativeDfsControl.Files
def coordinate:(s:Bool)→(q:Query s)→Fin 4→ℤ
  | false,q=>amplitudeEntries q.i.gs q.i.x q.i.z q.address q.σ
  | true,q=>QuantumDoubledOrdered.entries q.i.gs q.i.x q.i.z q.i.J q.address q.σ
theorem splitL (q:Query s) (h:q.isLeft=true):finSumFinEquiv.symm q.address=Sum.inl (L q h):=by
  have e:finSumFinEquiv (.inl (L q h):Fin (lefts s q.i)⊕Fin (rights s q.i))=q.address:=Fin.ext rfl
  exact (congrArg finSumFinEquiv.symm e.symm).trans (finSumFinEquiv.symm_apply_apply _)
theorem splitR (q:Query s) (h:q.isLeft≠true):finSumFinEquiv.symm q.address=Sum.inr (R q h):=by
  have bound:lefts s q.i≤q.address.val:=by by_contra! low;exact h (decide_eq_true low)
  have e:finSumFinEquiv (.inr (R q h):Fin (lefts s q.i)⊕Fin (rights s q.i))=q.address:=by
    apply Fin.ext;change lefts s q.i+(q.address.val-lefts s q.i)=q.address.val;omega
  exact (congrArg finSumFinEquiv.symm e.symm).trans (finSumFinEquiv.symm_apply_apply _)
theorem unmask_amp (q:Query false):coords (packet false q).value=coordinate false q:=by
  rw [packet,coordinate,amplitudeEntries];by_cases h:q.isLeft=true
  · have key:((finSumFinEquiv : Fin (list_ q.i.gs q.i.x q.i.z).length ⊕ Fin (list_ q.i.gs q.i.x q.i.z).length ≃ _).symm q.address)=Sum.inl (L q h):=splitL q h
    rw [dif_pos h,key];change coords (halfValue true _ (q.layer false))=coords (halfValue true _ (QuantumNetwork.extend q.σ))
    rw [plain];apply congrArg coords
    have src:=amplitude_at q.i.gs q.i.x q.i.z (L q h) false q.σ
    simpa only [Query.vector,h,Bool.not_true,Query.full,Query.localID,L] using src
  · have key:((finSumFinEquiv : Fin (list_ q.i.gs q.i.x q.i.z).length ⊕ Fin (list_ q.i.gs q.i.x q.i.z).length ≃ _).symm q.address)=Sum.inr (R q h):=splitR q h
    rw [dif_neg h,key];change coords (halfValue false _ (q.layer false))=coords (halfValue false _ (QuantumNetwork.extend q.σ))
    rw [plain];apply congrArg coords
    have src:=amplitude_at q.i.gs q.i.x q.i.z (R q h) true q.σ;have f:q.isLeft=false:=Bool.eq_false_iff.mpr h
    simpa only [Query.vector,f,Bool.not_false,Query.full,Query.localID,R] using src
theorem unmask_double (q:Query true):coords (packet true q).value=coordinate true q:=by
  let v:=QuantumDoubledOrdered.vertices q.i.gs q.i.x q.i.z q.i.J
  let left:=leftId q.i.gs q.i.x q.i.z q.i.J;let right:=rightId q.i.gs q.i.x q.i.z
  rw [packet,coordinate,QuantumDoubledOrdered.entries,QuantumDoubledOrdered.numbered]
  by_cases h:q.isLeft=true
  · let a:=left.symm (L q h)
    have number:v.symm q.address=.inl a:=by
      have pre:v (.inl a)=q.address:=by apply Fin.ext;change (left a).val=q.address.val;exact congrArg Fin.val (left.apply_symm_apply (L q h))
      exact (congrArg v.symm pre.symm).trans (v.symm_apply_apply _)
    rw [dif_pos h,left_meaning,number];apply congrArg coords
    have id_:left a=L q h:=left.apply_symm_apply _
    have got:=doubled_left q.i.gs q.i.x q.i.z q.i.J a q.σ
    change leftWord _ _ _ _ a ((restore (filter_ false _ _ (left a).val) q.σ)∘_)=_ at got
    rw [id_] at got
    simpa only [Query.vector,h,Bool.not_true,Query.full,Query.localID,L] using got
  · let a:=right.symm (R q h)
    have number:v.symm q.address=.inr a:=by
      have pre:v (.inr a)=q.address:=by
        apply Fin.ext;change lefts true q.i+(right a).val=q.address.val;rw [show right a=R q h from right.apply_symm_apply _]
        change lefts true q.i+(q.address.val-lefts true q.i)=q.address.val
        have b:lefts true q.i≤q.address.val:=by by_contra! low;exact h (decide_eq_true low)
        omega
      exact (congrArg v.symm pre.symm).trans (v.symm_apply_apply _)
    rw [dif_neg h,right_meaning,number];apply congrArg coords
    have id_:right a=R q h:=right.apply_symm_apply _;have f:q.isLeft=false:=Bool.eq_false_iff.mpr h
    have got:=doubled_right q.i.gs q.i.x q.i.z q.i.J a q.σ
    change rightWord _ _ _ _ a ((restore (filter_ true _ _ (right a).val) q.σ)∘_)=_ at got
    rw [id_] at got
    simpa only [Query.vector,f,Bool.not_false,Query.full,Query.localID,R] using got
theorem correct (s:Bool) (q:Query s):coords (packet s q).value=coordinate s q:=by cases s with | false=>exact unmask_amp q | true=>exact unmask_double q
theorem original (s:Bool):Prints (Query.source (s:=s)) (fun q=>NativeMonicHorner.coefficients (QuantumMatrixPass.width (length q.i)) 3 (coordinate s q)):=by
  apply (physical s).congr;intro q;unfold QuantumLocalArithmetic.words;rw [correct]
#print axioms original
end Paper7.QuantumKernelNative
end
