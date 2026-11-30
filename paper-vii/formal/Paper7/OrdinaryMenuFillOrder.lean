import Paper7.OrdinaryMenuPublicClassFill

/-! Canonical ordinals for the added variables. The first segment enumerates
columns and consecutive odd pairs. The second enumerates columns, rows and
repetitions. The spellings agree with the two components of the actual host. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FillFiles
open SourceFilling NativePhysicalSlots
open scoped BigOperators Classical
structure Data where
  a:ℕ
  r:ℕ
  L:(Fin a→Fin r)→(Fin a→Fin r)→ℕ
  H:ℕ
namespace Data
abbrev W (p:Data):=Fin p.a→Fin p.r
abbrev order (p:Data):Order p.W:=Order.digits p.a p.r
abbrev n (p:Data):=p.order.n
def col (p:Data)(j:Fin p.n):=p.order.name j
def weight(p:Data)(c r:Fin p.n):=p.L (p.col r) (p.col c)
def odd (p:Data)(c r:Fin p.n):Bool:=decide (Odd (p.weight c r))
def o(p:Data)(c:Fin p.n):ℕ:=(NativePhysicalSlots.slots (p.odd c)).length
theorem count(p:Data)(c:Fin p.n):p.o c=Fintype.card (OddRows p.L (p.col c)):=
  (p.order.restrict (fun r=>Odd (p.L r (p.col c)))).length_eq
def pairs (p:Data)(c:Fin p.n):ℕ:=p.o c/2
def fill (p:Data)(c r:Fin p.n):ℕ:=halfFill p.H (p.weight c r)
def allPairs (p:Data):ℕ:=∑c,p.pairs c
def allFill (p:Data):ℕ:=∑c,∑r,p.fill c r
def fresh(p:Data):ℕ:=p.allPairs+p.allFill
theorem actual (p:Data):p.fresh=(freshOrder p.order p.order p.L p.H).n:=by
  unfold fresh allPairs allFill pairs; simp only [count];rfl

abbrev PairsAt (p:Data):=(c:Fin p.n)×Fin (p.pairs c)
abbrev CopiesAt (p:Data):=(c:Fin p.n)×(r:Fin p.n)×Fin (p.fill c r)
def pairUnits (p:Data):p.PairsAt≃((c:p.W)×Pairs p.L c):=
  (Equiv.sigmaCongrRight (fun i=>finCongr (congrArg (fun z:ℕ=>z/2) (p.count i)))).trans
    (Equiv.sigmaCongrLeft (β:=fun c=>Pairs p.L c) p.order.name)
def copies (p:Data):p.CopiesAt≃((c:p.W)×(r:p.W)×Fin (halfFill p.H (p.L r c))):=
  (Equiv.sigmaCongrRight (fun c=>Equiv.sigmaCongrLeft
    (β:=fun r=>Fin (halfFill p.H (p.L r (p.col c)))) p.order.name)).trans
    (Equiv.sigmaCongrLeft (β:=fun c=>(r:p.W)×Fin (halfFill p.H (p.L r c))) p.order.name)
def pairOrdinals(p:Data):Fin p.allPairs≃p.PairsAt:=finSigmaFinEquiv.symm
def repeatOrdinals(p:Data):Fin p.allFill≃p.CopiesAt:=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight (fun _=>finSigmaFinEquiv.symm))
def added (p:Data):Order (New p.L p.H):=
  ⟨p.fresh,finSumFinEquiv.symm.trans (((p.pairOrdinals.trans p.pairUnits).sumCongr
    (p.repeatOrdinals.trans p.copies)))⟩
theorem correction(p:Data)(k:Fin p.allPairs):
    p.added.name (k.castAdd p.allFill)=.inl (p.pairUnits (p.pairOrdinals k)):=by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (k.castAdd p.allFill))=_
  rw [finSumFinEquiv_symm_apply_castAdd];rfl
theorem extra(p:Data)(k:Fin p.allFill):
    p.added.name (Fin.natAdd p.allPairs k)=.inr (p.copies (p.repeatOrdinals k)):=by
  change (Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd p.allPairs k))=_
  rw [finSumFinEquiv_symm_apply_natAdd];rfl
theorem matched_row(p:Data)(ev:∀c,Even (∑r,p.L r c))(c:Fin p.n)(j:Fin (p.pairs c))(b:Bool):
    ((matched p.order p.L ev (p.col c) ((p.pairUnits ⟨c,j⟩).2,b)).val)=
      p.col (physical (p.odd c) (⟨b.toNat+2*j.val,by have h:j.val<p.o c/2:=j.isLt;cases b <;>simp <;>omega⟩:Fin (p.o c))):=by
  unfold matched Order.equal Order.pair Order.restrict Order.select
  apply congrArg p.order.name
  apply congrArg (physical (p.odd c))
  apply Fin.ext
  cases b <;>rfl
end Data
end Paper7.OrdinaryMenuPublic.FillFiles
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.correction
#print axioms Paper7.OrdinaryMenuPublic.FillFiles.Data.matched_row
