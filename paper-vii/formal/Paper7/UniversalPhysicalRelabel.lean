import Paper7.UniversalPhysicalRewrite

set_option maxHeartbeats 300000

/-! Changing the mathematical names of input ports by the supplied finite
encoding changes no bytes and requires no new field constants. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream MvPolynomial

theorem record_relabel {I J K:Type} [Zero K] [One K] (c:Constants K) (a:Codec J) (e:I≃J)
    {n:ℕ} (g:RawGate J n) (tail:Tape) :
    (record (a.via e) n).put (replaceGate c (fun j=>.inl (e.symm j)) g) tail=(record a n).put g tail := by
  cases g with
  | input j=>change false::a.put (e (e.symm j)) tail=false::a.put j tail;rw [e.apply_symm_apply]
  | constant=>rfl
  | add=>rfl
  | sub=>rfl
  | mul=>rfl
  | oneMinus=>rfl

theorem body_relabel {I J K:Type} [Zero K] [One K] (c:Constants K) (a:Codec J) (e:I≃J)
    {n:ℕ} (p:Program (RawGate J) n) (tail:Tape) :
    (BitStream.program (record (a.via e)) n).put (replace c (fun j=>.inl (e.symm j)) p) tail=
      (BitStream.program (record a) n).put p tail := by
  induction p with
  | empty=>rfl
  | @push n p g ih=>
    change (record (a.via e) n).put (replaceGate c (fun j=>.inl (e.symm j)) g)
      ((BitStream.program (record (a.via e)) n).put (replace c (fun j=>.inl (e.symm j)) p) tail)=
      (record a n).put g ((BitStream.program (record a) n).put p tail)
    rw [record_relabel,ih]

theorem file_relabel {I J K:Type} [Zero K] [One K] (c:Constants K) (a:Codec J) (e:I≃J)
    (q:BitStream.File (RawGate J)) :
    (file (a.via e)).bits ⟨q.1,replace c (fun j=>.inl (e.symm j)) q.2.1,q.2.2⟩=(file a).bits q := by
  change header.put q.1 ((BitStream.program (record (a.via e)) q.1).put _ _)=_
  rw [body_relabel]
  rfl

theorem file_input_put {I:Type} (a b:Codec I) (same:∀i t,a.put i t=b.put i t)
    (q:BitStream.File (RawGate I)) : (file a).bits q=(file b).bits q := by
  have gate {n:ℕ} (g:RawGate I n) (t:Tape):(record a n).put g t=(record b n).put g t:=by
    cases g with
    | input i=>change false::a.put i t=false::b.put i t;rw [same]
    | constant=>rfl
    | add=>rfl
    | sub=>rfl
    | mul=>rfl
    | oneMinus=>rfl
  have body {n:ℕ} (p:Program (RawGate I) n) (t:Tape):
      (BitStream.program (record a) n).put p t=(BitStream.program (record b) n).put p t:=by
    induction p with
    | empty=>rfl
    | @push n p g ih=>
      change (record a n).put g ((BitStream.program (record a) n).put p t)=
        (record b n).put g ((BitStream.program (record b) n).put p t)
      rw [gate,ih]
  change header.put q.1 ((BitStream.program (record a) q.1).put q.2.1 _)=_
  rw [body]
  rfl

theorem soft_relabel {I J K:Type} [Fintype I] [Fintype J] [CommRing K]
    (e:I≃J) (f:(I→Bool)→Bool) :
    eval₂ C (fun z:J×Bool=>(X (e.symm z.1,z.2):MvPolynomial (I×Bool) K))
      (VerifierSoft.polynomial (R:=K) (fun x=>f (x∘e)))=VerifierSoft.polynomial (R:=K) f := by
  classical
  rw [VerifierSoft.apply_polynomial _ C (fun j b=>(X (e.symm j,b):MvPolynomial (I×Bool) K))]
  unfold VerifierSoft.polynomial VerifierSoft.count
  let eqv:(I→Bool)≃(J→Bool):=Equiv.arrowCongr e (Equiv.refl Bool)
  rw [←Equiv.sum_comp eqv]
  apply Finset.sum_congr rfl
  intro x _
  have xx:eqv x∘e=x:=by funext i;simp [eqv]
  dsimp only
  rw [xx]
  split
  · change (∏j:J,(X (e.symm j,x (e.symm j)):MvPolynomial (I×Bool) K))=∏i:I,X (i,x i)
    exact Equiv.prod_comp e.symm (fun i=>(X (i,x i):MvPolynomial (I×Bool) K))
  · rfl

end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.soft_relabel
