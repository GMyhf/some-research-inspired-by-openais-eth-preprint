import Paper7.DNNFOriginalPublicWholeClock

/-! The only nonblank cells in the whole compiler's initial machine
are the user's binary file on one fixed two-track input tape. Every
head starts at the origin. No parameters or exponential padding occur. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Fold Emitter Interpreter RecordSource
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized

set_option maxRecDepth 8192

def input8 (k : ℕ):Fin (k+1+5):=⟨k,by omega⟩
def input2 (k : ℕ):=TrackPairs.index (input8 k) (0:Fin 4)
def inputPort (P : Printer RecordSource.Sym 6):=TrackPairs.index (input2 (writerCount P)) (0:Fin 2)

theorem first_input (alpha : Streaming.Alphabet (Option X) 8) (k : ℕ) (xs : List X) (i : Fin (k+1+1)) (z : ℤ) (j : Fin 8):
    Replay.media k alpha xs i z j=if i.val=k then alpha.put (disk xs z) j else false:=by
  refine Fin.lastCases ?_ (fun q=>Fin.lastCases ?_ (fun l=>?_) q) i
  · simp only [Replay.media,Fin.lastCases_last,Fin.val_last,if_neg (by omega : k+1≠k)]
  · simp only [Replay.media,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.coe_castSucc,Fin.val_last,if_true]
  · simp only [Replay.media,Fin.lastCases_castSucc,Fin.coe_castSucc,if_neg (Nat.ne_of_lt l.isLt)]

theorem base_file (r u k : ℕ) (alpha : Streaming.Alphabet (Option X) 8) (xs : List X) (i : Fin (k+1+5)) (z : ℤ) (j : Fin 8):
    (Replay.source r u k alpha xs (fun _=>false)).tape i z j=if i=input8 k then alpha.put (disk xs z) j else false:=by
  let layout:=Physical.Producer.front (k+1)
  simp only [Replay.source,Physical.Producer.bootConfig,Sequential.leftState,MultiTape.Placement.fill,Physical.Producer.allTracks,Placement.Layout.refl,Replay.start,Replay.raw]
  cases h:(Physical.Producer.front (k+1)).lookup i with
  | none=>
    have ne:i≠input8 k:=by
      intro e;subst i;have slot:layout.slot ((Fin.last k).castSucc)=input8 k:=Fin.ext rfl
      rw [←slot,layout.lookup_slot] at h;contradiction
    simp [ne,Physical.Producer.background]
  | some q=>
    have ind:layout.slot q=i:=layout.slot_lookup i q h
    have eq:i.val=q.val:=(congrArg Fin.val ind).symm
    change Replay.media k alpha xs q z j=_
    rw [first_input]
    by_cases s:q.val=k
    · rw [if_pos s,if_pos (Fin.ext (eq.trans s))]
    · rw [if_neg s,if_neg (fun E=>s (eq.symm.trans (congrArg Fin.val E)))]

theorem symbol_pair (xs : List Bool) (z : ℤ) (j : Fin 2):
    binarySymbol.put (disk xs z) (TrackPairs.index (0:Fin 4) j)=RawWriter.sourceCell (Fields.word xs) z j:=by
  fin_cases j
  · change (disk xs z).getD false=RawWriter.sourceCell (Fields.word xs) z 0
    by_cases neg:z<0
    · simp [disk,neg,RawWriter.sourceCell]
    · by_cases fit:z.toNat<xs.length
      · simp [disk,neg,fit,RawWriter.sourceCell,Fields.word]
      · simp [disk,neg,fit,RawWriter.sourceCell,Fields.word]
  · change (disk xs z).isSome=RawWriter.sourceCell (Fields.word xs) z 1
    by_cases neg:z<0
    · simp [disk,neg,RawWriter.sourceCell]
    · by_cases fit:z.toNat<xs.length
      · simp [disk,neg,fit,RawWriter.sourceCell,Fields.word]
      · simp [disk,neg,fit,RawWriter.sourceCell,Fields.word]

theorem dual_file (r u k : ℕ) (xs : List Bool) (i : Fin ((k+1+5)*4)) (z : ℤ) (j : Fin 2):
    (Replay.dualSeed r u k binarySymbol xs).tape i z j=if i=input2 k then RawWriter.sourceCell (Fields.word xs) z j else false:=by
  obtain ⟨⟨i,l⟩,rfl⟩:=finProdFinEquiv.surjective i
  change (Replay.source r u k binarySymbol xs (fun _=>false)).tape (TrackPairs.coordinates (TrackPairs.index i l)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index i l)).2 j)=_
  rw [TrackPairs.coordinates_index,base_file]
  by_cases h:i=input8 k
  · subst i;rw [if_pos rfl]
    by_cases e:l=0
    · subst l;rw [if_pos (show finProdFinEquiv (input8 k,(0:Fin 4))=input2 k from rfl)];exact symbol_pair xs z j
    · rw [if_neg (by intro same;exact e (congrArg Prod.snd (finProdFinEquiv.injective same)))]
      fin_cases l <;> try contradiction
      all_goals fin_cases j <;> rfl
  · rw [if_neg h,if_neg (by intro same;exact h (congrArg Prod.fst (finProdFinEquiv.injective same)))]

theorem binary_initial (P : Printer RecordSource.Sym 6) (xs : List Bool):
    (∀i,(begin_ P xs).head i=0) ∧ ∀i z j,(begin_ P xs).tape i z j=
      if i=inputPort P then RawWriter.sourceCell (Fields.word xs) z j else false:=by
  let r:=codeBits (writerFirst P)
  let u:=codeBits (writerLast P)
  let k:=writerCount P
  let C:=Replay.dualSeed r u k binarySymbol xs
  let out:=Replay.dualPort k
  constructor
  · intro i;change (if (TrackPairs.coordinates i).1=out then (0:ℤ) else C.head (TrackPairs.coordinates i).1)=0
    split
    · rfl
    · exact Replay.ordinary_heads r u k binarySymbol xs _
  · intro i z j;obtain ⟨⟨i,l⟩,rfl⟩:=finProdFinEquiv.surjective i
    change FamilyFile.Home.medium out C FamilyFile.Home.zeroes (TrackPairs.coordinates (TrackPairs.index i l)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index i l)).2 j)=_
    rw [TrackPairs.coordinates_index]
    by_cases li:l=0
    · subst l
      have floor_:FamilyFile.Home.medium out C FamilyFile.Home.zeroes i z (TrackPairs.index (0:Fin 2) j)=C.tape i z j:=by fin_cases j <;> rfl
      rw [floor_,dual_file]
      by_cases hit:i=input2 k
      · subst i;rw [if_pos rfl,if_pos (show finProdFinEquiv (input2 k,(0:Fin 2))=inputPort P from rfl)]
      · rw [if_neg hit,if_neg (by intro same;exact hit (congrArg Prod.fst (finProdFinEquiv.injective same)))]
    · rw [if_neg (by intro same;exact li (congrArg Prod.snd (finProdFinEquiv.injective same)))]
      fin_cases l <;> try contradiction
      fin_cases j <;> simp [FamilyFile.Home.medium,FamilyFile.Home.zeroes,TrackPairs.index,finProdFinEquiv]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.binary_initial
