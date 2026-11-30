import SharpFlowerDigit
import SharpFlowerMixedGap

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)

/-- Exact little-endian radix positions used by CP74 SparseCodes. A digit
equal to the last slot is padding and produces no occupied bit. -/
theorem equivalent_heart (k : ℕ) (a : HeartRequest) (small : a.code<(a.slots+1)^k) :
    heart k a = Finset.univ.filter (fun i : Fin a.slots => ∃ j : Fin k,
       (finFunctionFinEquiv.symm ⟨a.code,small⟩ j : Fin (a.slots+1)) = i.castSucc) := by
  ext i
  simp only [heart, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  rfl

structure RankedMask (k : ℕ) where
  entry : Mixed k
  code : ℕ
  ok : code < (entry.2.cand.q.n+1)^k
  mask_eq : (entry.2.cand.q.H:Finset (Fin entry.2.cand.q.n)) =
    heart k ⟨code,entry.2.cand.q.n⟩

def RankedMask.request {k : ℕ} (x : RankedMask k) : HeartRequest :=
  ⟨x.code,x.entry.2.cand.q.n⟩

def RankedMask.input {k : ℕ} (x : RankedMask k) : Word :=
  let a := x.entry.2
  pair x.request.input (pair (tally a.cand.M)
    (pair (pair (tally a.cand.q.target) (pair (mask a.cand.q.w 0) (records a.cand.q.rows)))
      (pair a.rank (pair a.bestRank (tally a.bestCost)))))

theorem from_rank_printer (k : ℕ) :
    Prints (RankedMask.input (k:=k)) (fun x=>x.entry.2.input) := by
  let s := RankedMask.input (k:=k)
  have first : Prints s (fun x=>x.request.input) := fst_ _ _
  have r := first.then_ ((actual_heart_mask k).reindex RankedMask.request)
  have h : Prints s (fun x=>bits x.entry.2.cand.q.H) := r.congr (fun x=>congrArg bits x.mask_eq.symm)
  have rest : Prints s (fun x=>
      pair (tally x.entry.2.cand.M)
        (pair (pair (tally x.entry.2.cand.q.target)
          (pair (mask x.entry.2.cand.q.w 0) (records x.entry.2.cand.q.rows)))
          (pair x.entry.2.rank (pair x.entry.2.bestRank (tally x.entry.2.bestCost))))) := snd_ _ _
  exact (rest.first.both (h.both rest.second.first)).both rest.second.second

/-- The numeric rank decoder and the genuine mixed-gap updater run on
the same ordinary machine. The source wire has no heart or gap field. -/
theorem actual_rank_to_first_min (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b C c : ℕ, ∃ time space : Mixed k → ℕ,
      ∀ x : RankedMask k,
      let R := C*(x.input.length+1)^c
      let P := A*(x.entry.2.input.length+1)^a
      let Q := B*(x.entry.2.input.length+1)^b
      ∃ u≤R+1+P+1+Q+time x.entry,
        Z.takes x.input (mixedResult k x.entry) u (max R (max P (Q+space x.entry))) := by
  obtain ⟨D,A,a,B,b,time,space,run_⟩ := actual_mixed_first_min k
  obtain ⟨Z,o,C,c,prep⟩ := forward (from_rank_printer k) D.device D.out
  refine ⟨⟨Z,o⟩,A,a,B,b,C,c,time,space,?_⟩
  intro x
  obtain ⟨u,hu,returned⟩ := run_ x.entry
  obtain ⟨v,hv,result⟩ := prep x (Fields.word (mixedResult k x.entry)) u _ returned
  exact ⟨v,by omega,result⟩

#print axioms equivalent_heart
#print axioms actual_rank_to_first_min
end ETHSharpOuter.SparseDfs.Flower
