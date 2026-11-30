import Paper7.NormalBarrierSparseWalshCITapeMapStage
import Paper7.NormalBarrierSparseWalshCITapeSignedExact

/-! Signed sorting and addition as one ordinary stage on a large
transaction file whose key and register widths depend on its source. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.Numbers

theorem signedStage {α:Type} (src:α→Word) (w k:α→ℕ) (rs:α→List SignedGroup.Entry)
    (width:N src w) (kw:N src k) (fixed:∀p,∀r∈rs p,r.1.length=k p):
    Stage src (fun p=>SignedGroup.source (w p) (k p) (rs p)) (fun p=>SignedGroup.result (w p) (k p) (rs p)) := by
  obtain ⟨D,o,A,a,work⟩:=SignedGroup.buckets
  obtain ⟨J,j,dim⟩:=shortNat (plus kw width)
  have poly:PolyBound (fun n=>A*(J*(n+1)^j+1)^a):=by repeat' first |exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,rate⟩:=poly
  refine ⟨D,o,C,c,?_⟩;intro p
  obtain ⟨u,cu,run⟩:=work (w p) (k p) (rs p) (fixed p)
  have qty:(rs p).length≤(SignedGroup.source (w p) (k p) (rs p)).length:=by
    simpa only [List.length_map] using TapeFold.count TapeSort.setup (k p) ((rs p).map (SignedGroup.ticket (w p)))
  have cost:A*(k p+w p+1)^a≤C*((src p).length+1)^c:=
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (dim p)) a)).trans (rate _)
  exact ⟨u,cu.trans (Nat.mul_le_mul (Nat.succ_le_succ qty) cost),run⟩

theorem trans {α:Type} {src x y z:α→Word} (a:Stage src x y) (b:Stage src y z):Stage src x z := by
  obtain ⟨D,o,A,e,f⟩:=a;obtain ⟨V,i,B,j,g⟩:=b
  have poly:PolyBound (fun n=>A*(n+1)^e+1+(A*(n+1)^e+1)*(B*(n+1)^j)):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,bound⟩:=poly
  refine ⟨call D o V,slot o i,C,c,?_⟩;intro p
  obtain ⟨t,pt,st⟩:=f p;obtain ⟨u,pu,su⟩:=g p
  obtain ⟨v,pv,sv⟩:=FileCall.executed D o V i _ _ _ _ _ _ _ st su
  let n:=(src p).length;let m:=(x p).length;let h:=A*(n+1)^e;let l:=B*(n+1)^j
  have sz:=Preparation.Decoder.size (show Preparation.Decoder.At D o (Fields.word (x p)) (Fields.word (y p)) t from ⟨t,le_rfl,st.1,st.2.1,st.2.2.1⟩)
  change (y p).length≤m+t at sz;change t≤(m+1)*h at pt;change u≤((y p).length+1)*l at pu
  have mid:(y p).length+1≤(m+1)*(h+1):=by rw [Nat.mul_add,Nat.mul_one];omega
  have cost:u≤(m+1)*((h+1)*l):=by rw [←Nat.mul_assoc];exact pu.trans (Nat.mul_le_mul_right _ mid)
  refine ⟨v,le_trans ?_ (Nat.mul_le_mul_left (m+1) (bound n)),TapeSort.clock sv⟩
  change v≤(m+1)*(h+1+(h+1)*l);rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega

end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.trans

