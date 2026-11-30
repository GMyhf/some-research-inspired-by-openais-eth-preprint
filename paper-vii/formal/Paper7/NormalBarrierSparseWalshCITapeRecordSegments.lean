import Paper7.NormalBarrierSparseWalshCITapeRecordTyped

/-! Exact record-fold segments compose at their actual intermediate
state and preserve the same short-state width on every input record. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RecordSegments
open NativeDfsControl.Files

def Runs (f:TapeFold.Spec S R) (M:ℕ) (s t:S) (x:List R) (out:Word):Prop:=
  TapeFold.process f s x=(t,out) ∧ TapeFold.sizes f M s x

theorem nil_ (f:TapeFold.Spec S R) (M:ℕ) (s:S) (size:(f.state s).length≤M):Runs f M s s [] []:=⟨rfl,size⟩
theorem one {f:TapeFold.Spec S R} {M:ℕ} {s:S} {b:R}
    (before:(f.state s).length≤M) (bit:(f.row b).length≤M) (chunk:(f.emit s b).length≤M)
    (after:(f.state (f.next_ s b)).length≤M):
    Runs f M s (f.next_ s b) [b] (f.emit s b) :=
  ⟨by simp [TapeFold.process],before,bit,chunk,after⟩
theorem append {f:TapeFold.Spec S R} {M:ℕ} {s t u:S} {xs ys:List R} {a b:Word}
    (first:Runs f M s t xs a) (last:Runs f M t u ys b):Runs f M s u (xs++ys) (a++b) := by
  induction xs generalizing s a with
  | nil=>
    have shape:(s,[])= (t,a):=first.1
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj shape
    simpa only [List.nil_append] using last
  | cons x xs ih=>
    obtain ⟨eq_,head,record,emitted,rest⟩:=first
    let v:=TapeFold.process f (f.next_ s x) xs
    have e:(v.1,f.emit s x++v.2)=(t,a):=eq_
    obtain ⟨e₁,e₂⟩:=Prod.mk.inj e
    have next:Runs f M (f.next_ s x) t xs v.2:=⟨by change v=(t,v.2);rw [←e₁],rest⟩
    obtain ⟨both,fit⟩:=ih next
    refine ⟨?_,head,record,emitted,fit⟩
    simp only [List.cons_append,TapeFold.process,both,←e₂,List.append_assoc]
end Paper7.NormalBarrier.SparseWalshCI.RecordSegments
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordSegments.append

