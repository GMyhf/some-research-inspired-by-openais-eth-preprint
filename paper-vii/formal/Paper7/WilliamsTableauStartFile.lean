import Paper7.WilliamsTableauNextFile

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape MainUniform MainUniform.Numbers MainUniform.SparseLogic MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files ReductionLanguages CircuitLanguages
theorem startBit (p:Program) (I:Instance) (z:Cell I.d) (i:Fin p.D.k) (b:Fin 2):
    (p.D.initial (Fields.word I.x)).tape i (pos I.T z) b=true ↔
    i.val=0 ∧ ∃j:Fin I.x.length,z.val=I.T+j.val ∧ (b.val≠0 ∨ I.x.get j=true):=by
  let at_:=pos I.T z
  have index (j:Fin I.x.length):z.val=I.T+j.val ↔ at_=(j.val:ℤ):=by dsimp [at_,pos];omega
  change seedValue _ (initialCell _ _ at_ _)=true↔_
  by_cases neg:at_<0
  · rw [initialCell,if_pos neg];change false=true↔_;constructor
    · exact False.elim ∘ Bool.noConfusion
    · rintro ⟨_,j,hit,_⟩;have:= (index j).mp hit;omega
  · rw [initialCell,if_neg neg]
    dsimp only [CircuitLanguages.Fields.word]
    by_cases valid:at_.toNat<I.x.length
    · rw [dif_pos valid]
      let j:Fin I.x.length:=⟨at_.toNat,valid⟩
      have hit:z.val=I.T+j.val:=(index j).mpr (Int.toNat_of_nonneg (Int.not_lt.mp neg)).symm
      have unique:∀k:Fin I.x.length,z.val=I.T+k.val→k=j:=by intro k same;apply Fin.ext;omega
      have exists_:(∃k:Fin I.x.length,z.val=I.T+k.val ∧ (b.val≠0∨I.x.get k=true))↔(b.val≠0∨I.x.get j=true):=by
        constructor
        · rintro ⟨k,eq_,v⟩;rwa [unique k eq_] at v
        · exact fun ok=>⟨j,hit,ok⟩
      rw [exists_];change seedValue _ (if i.val=0 then (if b.val=0 then Sum.inl j else .inr true) else .inr false)=true↔_
      by_cases first:i.val=0 <;>by_cases data:b.val=0 <;>simp [first,data,seedValue]
    · rw [dif_neg valid];change false=true↔_;constructor
      · exact False.elim ∘ Bool.noConfusion
      · rintro ⟨_,j,hit,_⟩;have h:= (index j).mp hit;have:=j.isLt;omega
namespace Access
variable {α:Type} {s:α→Word} {I:α→Instance}
theorem center (src:Computes s (Instance.source∘I)):
    WilliamsTableau.Fields.B s (Instance.d∘I) (Instance.T∘I):=
  WilliamsTableau.Fields.wider (fun x=>(I x).time_room) (WilliamsTableau.Fields.high (exponent src))
theorem initialValue (p:Program) (src:Computes s (Instance.source∘I)) (z:(x:α)→Cell (I x).d)
    (zs:WilliamsTableau.Fields.B s (Instance.d∘I) (fun x=>(z x).val)) (i:Fin p.D.k) (b:Fin 2):
    Test s (fun x=>(p.D.initial (CircuitLanguages.Fields.word (I x).x)).tape i (pos (I x).T (z x)) b=true):=by
  let n:=fun x=>(I x).x.length
  let key_:=key s (n:=n)
  have xfile:Computes s (Instance.x∘I):=src.second.first
  have len:N s n:=(NativeValueOracle.Capped.totalize xfile).length_.computes
  have old:Computes key_ (s∘Sigma.fst):=(copy key_).computes.first
  let datum:=fun (q:Item n)=>(I q.1).x.get q.2
  have data:Computes key_ (fun q=>[datum q]):=by
    apply FilterRank.bit_ key_ (n∘Sigma.fst) (fun q=>(I q.1).x.get) Sigma.snd _ (copy key_).computes.second
    apply (old.then_ (xfile.reindex Sigma.fst)).congr;intro q;exact (List.ofFn_get _).symm
  let gross:=fun q:Item n=>(I q.1).T+q.2.val
  have fit (q:Item n):gross q<2^(I q.1).d:=by
    have lo:=q.2.isLt;have cap: n q.1≤(I q.1).T:=(I q.1).room;have a:=(I q.1).area;dsimp [gross];omega
  have coord:WilliamsTableau.Fields.B key_ ((Instance.d∘I)∘Sigma.fst) gross:=by
    apply WilliamsTableau.Fields.add fit (old.then_ ((center src).reindex Sigma.fst))
    exact WilliamsTableau.Fields.unary (fun q=>(Nat.le_add_left ..).trans_lt (fit q))
      (old.then_ ((dSize src).reindex Sigma.fst)) (copy key_).computes.second
  have eq_:=WilliamsTableau.Fields.equal (fun q:Item n=>(z q.1).isLt) fit (old.then_ (zs.reindex Sigma.fst)) coord
  have valid:=someRow len (and_ eq_ (or_ (Fixed.fixedTest (b.val≠0)) (Fixed.boolTest data)))
  apply replace (and_ (Fixed.fixedTest (i.val=0)) valid);intro x;exact (startBit p (I x) (z x) i b).symm
theorem initialCellFile (p:Program) (src:Computes s (Instance.source∘I)) (t:(x:α)→Cell (I x).h) (z:(x:α)→Cell (I x).d)
    (ts:WilliamsTableau.Fields.B s (Instance.h∘I) (fun x=>(t x).val)) (zs:WilliamsTableau.Fields.B s (Instance.d∘I) (fun x=>(z x).val)):
    Test s (fun x=>((I x).row p (t x)).initial (I x).T (CircuitLanguages.Fields.word (I x).x) (z x)):=by
  apply and_
  · apply replace (Fixed.every (fun x i=>((I x).row p (t x)).reg i=p.D.control i)
      (fun i=>Fixed.bitEq (reg p src t ts i) (constant s [p.D.control i]).computes))
    intro x;exact funext_iff.symm
  apply and_
  · apply Fixed.every;intro i
    apply replace (WilliamsTableau.Fields.equal (fun x=>(((I x).row p (t x)).head i).isLt)
      (fun x=>(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt (I x).area) (head p src t ts i) (center src))
    intro x;unfold pos;omega
  · apply Fixed.every;intro i;apply Fixed.every;intro b
    apply replace (iff_ (Fixed.boolTest (cell_ p src t z ts zs i b)) (initialValue p src z zs i b));intro x
    exact Bool.eq_iff_iff.symm
end Access
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Access.initialCellFile
