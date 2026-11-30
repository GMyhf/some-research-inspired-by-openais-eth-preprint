import Paper7.WordMultiTapeUnaryPrinterHome

/-! For a single public length parameter the binary printer starts with
only that unary word, on one fixed physical track, and blank work tapes. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput
open CircuitLanguages.Preparation

def first_ (P : Printer (Option Bool) 1):Fin ((1+P.scratch)+1):=⟨0,by omega⟩
def inputPair (P : Printer (Option Bool) 1):=TrackPairs.index (first_ P) (1:Fin 2)
def inputPort (P : Printer (Option Bool) 1):=TrackPairs.index (inputPair P) (0:Fin 2)

theorem unary_empty (z : ℤ):UnaryLoader.bit 0 z=false:=by simp [UnaryLoader.bit]

theorem first_tape (P : Printer (Option Bool) 1) (n : ℕ) (i : Fin ((1+P.scratch)+1)) (z : ℤ) (j : Fin 4):
    (source_ P (fun _=>n)).tape i z j=if i=first_ P ∧ j=3 then UnaryLoader.bit n z else false:=by
  refine Fin.lastCases ?_ (fun p=>?_) i
  · have ne:Fin.last (1+P.scratch)≠first_ P:=by intro eq;have:=congrArg Fin.val eq;change 1+P.scratch=0 at this;omega
    simp [source_,UnaryLoader.input,Sequential.leftState,UnaryLoader.raw,UnaryLoader.tapes,ne]
  · have observe:(source_ P (fun _=>n)).tape p.castSucc z j=if j=3 then UnaryLoader.bit (rawValues P.scratch (fun _:Fin 1=>n) p) z else false:=by
      simp only [source_,UnaryLoader.input,Sequential.leftState,UnaryLoader.raw,UnaryLoader.tapes,Fin.lastCases_castSucc,Bool.false_and]
      fin_cases j <;>rfl
    rw [observe];by_cases hit:p.val=0
    · have eq:p.castSucc=first_ P:=Fin.ext hit
      have val:rawValues P.scratch (fun _:Fin 1=>n) p=n:=by simp [rawValues,hit]
      simp [eq,val]
    · have ne:p.castSucc≠first_ P:=fun eq=>hit (congrArg Fin.val eq)
      have val:rawValues P.scratch (fun _:Fin 1=>n) p=0:=by simp [rawValues,show ¬p.val<1 by omega]
      simp [ne,val,unary_empty]

theorem pair_tape (P : Printer (Option Bool) 1) (n : ℕ) (i : Fin (((1+P.scratch)+1)*2)) (z : ℤ) (j : Fin 2):
    (media P (fun _=>n)).tape i z j=if i=inputPair P ∧ j=1 then UnaryLoader.bit n z else false:=by
  obtain ⟨⟨q,h⟩,rfl⟩:=finProdFinEquiv.surjective i
  change (TrackPairs.media _).tape (TrackPairs.index q h) z j=_
  rw [sample,first_tape]
  by_cases eq:q=first_ P
  · subst q;fin_cases h <;>fin_cases j <;>simp [inputPair,TrackPairs.index,finProdFinEquiv]
  · have no:finProdFinEquiv (q,h)≠inputPair P:=fun e=>eq (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp [eq,no]

theorem bare (P : Printer (Option Bool) 1) (n : ℕ) (i) (z : ℤ) (j : Fin 2):
    (initial P (fun _=>n)).tape i z j=if i=inputPort P ∧ j=1 then UnaryLoader.bit n z else false:=by
  obtain ⟨⟨q,h⟩,rfl⟩:=finProdFinEquiv.surjective i
  change FamilyFile.Home.medium (port P) (media P (fun _=>n)) FamilyFile.Home.zeroes
    (TrackPairs.coordinates (TrackPairs.index q h)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index q h)).2 j)=_
  rw [TrackPairs.coordinates_index]
  by_cases eq:h=0
  · subst h
    have low:FamilyFile.Home.medium (port P) (media P (fun _=>n)) FamilyFile.Home.zeroes q z (TrackPairs.index (0:Fin 2) j)=(media P (fun _=>n)).tape q z j:=by fin_cases j <;>rfl
    rw [low,pair_tape];by_cases hit:q=inputPair P
    · subst q;change (if inputPair P=inputPair P ∧ j=1 then _ else _)=(if inputPort P=inputPort P ∧ j=1 then _ else _);simp
    · have ne:finProdFinEquiv (q,(0:Fin 2))≠inputPort P:=fun e=>hit (congrArg Prod.fst (finProdFinEquiv.injective e))
      simp [hit,ne]
  · have ne:finProdFinEquiv (q,h)≠inputPort P:=fun e=>eq (congrArg Prod.snd (finProdFinEquiv.injective e))
    simp only [ne,false_and,if_false]
    fin_cases h <;>try contradiction
    fin_cases j <;>simp [FamilyFile.Home.medium,FamilyFile.Home.zeroes,TrackPairs.index,finProdFinEquiv]

theorem fixed_initial (P : Printer (Option Bool) 1) (n : ℕ):
    (initial P (fun _=>n)).register=(initial P (fun _=>0)).register:=by
  simp only [initial,FamilyFile.Home.initial,TrackPairs.media,FamilyFile.Home.source,Sequential.leftState,FamilyFile.Home.frame,control P (fun _=>n)]

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.BinaryOutput.bare
