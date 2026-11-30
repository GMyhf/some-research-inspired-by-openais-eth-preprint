import Paper7.DNNFOriginalPublicRawPlanes

/-! The existing structural parser and local-table computer start from
the same encoded original bytes on their actual distinguished tape.
Their zero heads and all unused physical lanes are checked explicitly. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open SourceTape SourceTape.BagSource WordSimulation.MultiTape CounterCode

theorem recontrol (b : Fin r→Bool) (C : Config q k 8) (port : Fin k) (xs : List Raw.Input) (known : Initial C port xs) :
    Initial (Sequential.leftState b C) port xs:=⟨known.heads,known.tape⟩

theorem reader (k : ℕ) (xs : List Raw.Input) : Initial (Fold.Replay.raw k Raw.alphabet xs) (Fin.last k).castSucc xs:=by
  refine ⟨rfl,?_⟩;intro i z h
  refine Fin.lastCases ?_ (fun i=>?_) i
  · have ne:Fin.last (k+1)≠(Fin.last k).castSucc:=(Fin.castSucc_ne_last _).symm
    simp only [Fold.Replay.raw,Fold.Replay.media,Fin.lastCases_last,if_neg ne]
  · refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fold.Replay.raw,Fold.Replay.media,Fin.lastCases_castSucc,Fin.lastCases_last,if_true]
    · have ne:j.castSucc.castSucc≠(Fin.last k).castSucc:=fun eq_=>Fin.castSucc_ne_last _ (Fin.castSucc_injective _ eq_)
      simp only [Fold.Replay.raw,Fold.Replay.media,Fin.lastCases_castSucc,if_neg ne]

theorem placed (p : Placement.Layout k K) (background : Config q K 8) (C : Config q k 8) (port : Fin k) (xs : List Raw.Input)
    (zero:background.head=fun _=>0) (blank:∀i z j,background.tape i z j=false) (base : Initial C port xs) :
    Initial (Placement.fill p (.refl 8) background C) (p.slot port) xs:=by
  constructor
  · funext i;simp only [Placement.fill,zero,base.heads];cases p.lookup i <;> rfl
  · intro i z j
    by_cases hit:i=p.slot port
    · subst i;simp only [Placement.fill,Placement.Layout.refl,p.lookup_slot,base.tape]
    · cases result_:p.lookup i with
      | none=>simp only [Placement.fill,Placement.Layout.refl,result_,blank,if_neg hit]
      | some h=>
        have ne:h≠port:=by intro eq_;subst h;exact hit (p.slot_lookup _ _ result_).symm
        simp only [Placement.fill,Placement.Layout.refl,result_,base.tape,if_neg ne,if_neg hit]

def parserPort:=PrefixFile.front.slot ((Fin.last 7).castSucc)
def tablePort:=(RecordSource.Physical.Producer.front (LocalScanner.registerCount+1)).slot ((Fin.last LocalScanner.registerCount).castSucc)

theorem parser (xs : List Raw.Input) : Initial (PrefixFile.originalInput xs) parserPort xs:=by
  apply recontrol
  apply placed PrefixFile.front (PrefixFile.background _) _ _ xs rfl (fun _ _ _=>rfl)
  apply recontrol
  apply recontrol
  exact reader 7 xs

theorem locals (xs : List Raw.Input) : Initial (LocalScanner.boot xs) tablePort xs:=by
  apply recontrol
  apply placed (RecordSource.Physical.Producer.front _) (RecordSource.Physical.Producer.background _ _ (fun _=>false)) _ _ xs rfl
  · intro i z j;simp [RecordSource.Physical.Producer.background]
  apply recontrol
  exact reader LocalScanner.registerCount xs

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.locals
