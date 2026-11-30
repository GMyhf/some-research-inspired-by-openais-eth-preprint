import Paper7.NormalBarrierSparseWalshCITapeTrialResiduals

/-! Restricting the combined trial file to one selected seed preserves
the entire coefficient model, including a possible stored zero. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.SurvivingRows
open QuadraticVerifier QuotientRecovery Storage Condenser TapeSeed MomentRows VectorRows GuessRow RankRow ScoringRows SparseRounds
open NativeDfsControl NativeDfsControl.Files NativeBinary
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem member {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (v:X p.v×ℤ) (xs:List (TrialRows.Key p t×ℤ)):
    v∈ScoringRows.selected s xs↔((s,v.1),v.2)∈xs := by
  induction xs with
  | nil=>simp [ScoringRows.selected]
  | cons a xs ih=>
    rcases a with ⟨⟨j,x⟩,z⟩;rcases v with ⟨i,y⟩
    by_cases eq_:j=s
    · subst j;simp [ScoringRows.selected,ih]
    · simp [ScoringRows.selected,eq_,ih,Ne.symm eq_]
theorem key_mem {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (x:X p.v) (xs:List (TrialRows.Key p t×ℤ)):
    x∈(ScoringRows.selected s xs).map Prod.fst↔(s,x)∈xs.map Prod.fst := by
  constructor
  · intro h;obtain ⟨⟨y,z⟩,mem,rfl⟩:=List.mem_map.mp h
    exact List.mem_map_of_mem ((member ..).mp mem)
  · intro h;obtain ⟨⟨⟨j,y⟩,z⟩,mem,eq_⟩:=List.mem_map.mp h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq_
    exact List.mem_map.mpr ⟨(y,z),(member ..).2 mem,rfl⟩
theorem unique {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (xs:List (TrialRows.Key p t×ℤ)) (un:(xs.map Prod.fst).Nodup):
    ((ScoringRows.selected s xs).map Prod.fst).Nodup := by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons e xs ih=>
    rcases e with ⟨⟨j,x⟩,z⟩;obtain ⟨fresh,tail⟩:=List.nodup_cons.mp un
    by_cases eq_:j=s
    · subst j;rw [ScoringRows.selected,if_pos rfl,List.map_cons,List.nodup_cons]
      exact ⟨fun m=>fresh ((key_mem s x xs).1 m),ih tail⟩
    · rw [ScoringRows.selected,if_neg eq_];exact ih tail
def survivor (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):=ScoringRows.selected s (m.candidates t)
theorem keys (m:Model) (t:ℕ):(m.candidates t).map Prod.fst=m.keys t:=by simp [Model.candidates,Function.comp_def]
theorem nodup (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):((survivor m t s).map Prod.fst).Nodup:=by
  apply unique;rw [keys];exact KeyedSums.unique ..
theorem value (m:Model) (t:ℕ) (s:Fin (seeds m.p t)) (e:X m.p.v×ℤ) (h:e∈survivor m t s):e.2=m.trial t s e.1 := by
  obtain ⟨a,_,eq_⟩:=List.mem_map.mp ((member s e (m.candidates t)).1 h)
  have pt:a=(s,e.1):=congrArg Prod.fst eq_
  exact (congrArg Prod.snd eq_).symm.trans (pt ▸ value_eq m t s e.1)
theorem covering (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):
    Decoding.support (m.trial t s)⊆((survivor m t s).map Prod.fst).toFinset := by
  intro x hx;apply List.mem_toFinset.mpr
  by_contra lost
  have zero:ModelProjection.read (survivor m t s) x=0:=KeyedSums.absent x _ lost
  rw [show ModelProjection.read (survivor m t s)=m.trial t s from candidates_read m t s] at zero
  exact (Finset.mem_filter.mp hx).2 zero
theorem some_key (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):∃x,(s,x)∈m.keys t := by
  let f:=fun i:Fin (2^(m.p.B t))=>(m.rank t).weight (s,i)
  have n:0<(picked (m.rank t) s).length:=by
    change 0<((Largest.sorted f (List.finRange _)).take (2*m.p.k)).length
    rw [List.length_take,(Largest.perm f _).length_eq,List.length_finRange]
    exact lt_min (Nat.mul_pos (by decide) (valid_ m)) (Nat.two_pow_pos _)
  obtain ⟨i,inside⟩:=List.exists_mem_of_length_pos n
  let v:=(guess_ ((m.rank t).job (s,i)),gain ((m.rank t).job (s,i)))
  have h:TrialRows.trial s v∈m.bag t:=List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,List.mem_finRange s,List.mem_map_of_mem (List.mem_map_of_mem inside)⟩)
  exact ⟨v.1,(KeyedSums.occurs _ _ _).2 (List.mem_map_of_mem h)⟩
theorem nonempty (m:Model) (t:ℕ) (s:Fin (seeds m.p t)):survivor m t s≠[] := by
  obtain ⟨x,h⟩:=some_key m t s
  have k: x∈(survivor m t s).map Prod.fst:=(key_mem ..).2 (by rw [keys];exact h)
  intro nil;rw [nil] at k;exact List.not_mem_nil k
end Paper7.NormalBarrier.SparseWalshCI.SurvivingRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.SurvivingRows.covering

