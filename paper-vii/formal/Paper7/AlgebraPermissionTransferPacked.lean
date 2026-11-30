import Paper7.AlgebraPermissionTransferInput
import Paper7.AlgebraPermissionGaussianMachine

/-! Standard ordinary input and output for the complete interpolation
arithmetic. The dimensions and every matrix, target and response bit
arrive on the source. The single fixed transducer builds its constants. -/
namespace Paper7.PermissionTransferPacked
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRectangle PermissionGaussianCapacity
  PermissionTransferInput PermissionTransferCombined CircuitLanguages ReductionLanguages

def code_ (r c b:ℕ):List Row:=let w:=precision c b+1
  setup w r c++PermissionTransferCombined.code_ r c b 0 (target w r c) (replies w r c) (marker w r c+1) (start w r c)
def family:Family 3:=let r:Term 3:=.var 0;let c:Term 3:=.var 1;let b:Term 3:=.var 2
  let w:=(PermissionGaussianMachine.precT c b).plus (.constant 1);let t:=w.times (r.times c);let y:=t.plus (w.times c)
  let o:=(y.plus (w.times r)).plus (.constant 1)
  .seq (setupT w r c) (PermissionTransferCombined.emit r c b (.constant 0) t y o (o.plus w))
def output (r c b:ℕ):=answer r c b (start (precision c b+1) r c)
theorem printed (p:Fin 3→ℕ):family.rows p=code_ (p 0) (p 1) (p 2):=by
  simp only [family,Family.rows,PermissionTransferInput.printed,PermissionTransferCombined.printed,PermissionGaussianMachine.precT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,code_,start,marker,replies,target,precision,work,PermissionGaussianPhysicalCells.bits]

theorem result (r c b:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ)
    (height:∀j:Fin (c+1),Height (PermissionTransferGramDet.matrix r c j A V) b) (nz:cof r c c A V≠0)
    (div:cof r c c A V∣sum_ r c A V Y) (ds:(cof r c c A V).natAbs<2^precision c b) (zs:(sum_ r c A V Y).natAbs<2^precision c b):
    let w:=precision c b+1;let xs:=file w r c A V Y;let m:=NativeBinary.memory xs
    view (rows 0 m (code_ r c b)) (output r c b) w=encode w ((sum_ r c A V Y/cof r c c A V:ℤ):Word w):=by
  let w:=precision c b+1;let xs:=file w r c A V Y;let m:=NativeBinary.memory xs
  let v:=target w r c;let y:=replies w r c;let t:=marker w r c;let o:=t+1;let d:=start w r c
  let q:=rows 0 m (setup w r c)
  have tv:0+w*(r*c)=v:=Nat.zero_add _
  have vy:v+w*c=y:=rfl;have yt:y+w*r=t:=rfl;have od:o+w=d:=rfl
  have td:t≤d:=by unfold o at od;omega
  obtain ⟨table_,vector_,reply_⟩:=input w r c A V Y
  obtain ⟨prev,one_⟩:=ready w r c m
  have keep (i:ℕ) (hi:i<t):q i=m i:=prev i hi
  have mat:=PermissionGaussianRectangle.keep (show 0+w*(r*c)≤t by omega) _ m q keep table_
  have vs (i:ℕ) (hi:i<c):view q (v+w*i) w=encode w (V i:Word w):=
    (below_view m q t _ w keep ((PermissionJetProductCell.after w v i c hi).trans (by omega))).trans (vector_ i hi)
  have ys (i:ℕ) (hi:i<r):view q (y+w*i) w=encode w (Y i:Word w):=
    (below_view m q t _ w keep ((PermissionJetProductCell.after w y i r hi).trans yt.le)).trans (reply_ i hi)
  change view (rows 0 m (code_ r c b)) (output r c b) w=_
  rw [code_,rows_append]
  have ac:0+w*(r*c)≤d:=by omega
  have vc:v+w*c≤d:=by omega
  have yc:y+w*r≤d:=yt.le.trans td
  exact PermissionTransferCombined.value r c b 0 v y o d q A V Y height ac vc yc od.le mat vs ys one_ nz div ds zs

theorem binary_file:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun n=>C*(n+1)^e) ∧
    ∀(r c b:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ),
    (∀j:Fin (c+1),Height (PermissionTransferGramDet.matrix r c j A V) b)→cof r c c A V≠0→cof r c c A V∣sum_ r c A V Y→
    (cof r c c A V).natAbs<2^precision c b→(sum_ r c A V Y).natAbs<2^precision c b→
    let w:=precision c b+1;let xs:=file w r c A V Y;let source:=RawFamily.binarySource (by decide:3≤252) ![r,c,b] xs
    view (NativeBinary.memory (Fields.bits (f source))) (RawFamily.outputBase source+output r c b) w=
      encode w ((sum_ r c A V Y/cof r c c A V:ℤ):Word w):=by
  obtain ⟨D,out,f,C,e,printer,exec⟩:=RawFamily.array_files family (by decide)
  refine ⟨D,out,f,C,e,printer,?_⟩;intro r c b A V Y ht nz div ds zs
  let w:=precision c b+1;let xs:=file w r c A V Y;let v:Fin 3→ℕ:=![r,c,b]
  have h:=exec v xs (output r c b) w;rw [printed] at h
  exact h.trans (result r c b A V Y ht nz div ds zs)

#print axioms result
#print axioms binary_file
end Paper7.PermissionTransferPacked
