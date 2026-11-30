import Paper7.NormalBarrierSparseWalshCIExecution

/-! Prune possible zero placeholders and undo preparation of the
ambient cube. The returned list contains precisely the nonzero
original frequency/value pairs and no repeated original address. -/
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery Trie CircuitEncoding Finset
open scoped BigOperators

theorem project_embed (w : ℕ) (u : X w) : (prepare w).project ((prepare w).embed u)=u := by
  let P : Padding w→Prop := fun p=>p.project (p.embed u)=u
  change P (prepare w)
  unfold prepare
  split <;> rfl

def active (m : Trie.Tree n) := (keys m).filter (fun i=>decide (read n m i≠0))

theorem active_iff (m : Trie.Tree n) (i : X n) : i∈active m ↔ read n m i≠0 := by
  simp only [active,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨represented _ _ h,h⟩⟩

def unpack (w : ℕ) (m : Trie.Tree (prepare w).width) := (active m).map fun v=>
  ((prepare w).project v,read (prepare w).width m v/(2:ℤ)^((prepare w).width-w))

theorem unpadded (C : X w→Bool) (m : Trie.Tree (prepare w).width) (correct : read (prepare w).width m=walsh (extended C)) :
    ∀u z,(u,z)∈unpack w m ↔ walsh C u≠0 ∧ z=walsh C u := by
  intro u z
  have all_:=prepared C
  have known:=all_.2.2.2.1
  have values:=all_.2.2.2.2.1
  have nz:(2:ℤ)^((prepare w).width-w)≠0:=by positivity
  constructor
  · intro h
    obtain ⟨v,hit,pair⟩:=List.mem_map.mp h
    have active_:= (active_iff m v).mp hit
    rw [correct] at active_
    obtain ⟨a,good,e⟩:=mem_map.mp (known ▸ (member (extended C) v).mpr active_)
    subst v
    have eu:=congrArg Prod.fst pair
    change (prepare w).project ((prepare w).embed a)=u at eu
    rw [project_embed] at eu;subst u
    have ez:=congrArg Prod.snd pair
    change read _ m ((prepare w).embed a)/_=z at ez
    rw [correct,values,Int.mul_ediv_cancel_left _ nz] at ez
    exact ⟨(member ..).mp good,ez.symm⟩
  · rintro ⟨good,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(prepare w).embed u,(active_iff _ _).mpr (by rw [correct,values];exact mul_ne_zero nz good),?_⟩
    change ((prepare w).project ((prepare w).embed u),read _ m ((prepare w).embed u)/_)=(u,walsh C u)
    rw [correct,values,Int.mul_ediv_cancel_left _ nz,project_embed]

theorem unique_unpacked (C : X w→Bool) (m : Trie.Tree (prepare w).width) (correct : read (prepare w).width m=walsh (extended C)) :
    ((unpack w m).map Prod.fst).Nodup := by
  rw [unpack,List.map_map]
  change ((active m).map (prepare w).project).Nodup
  apply List.Nodup.map_on _ ((nodup m).filter _) 
  intro u um v vm eq
  have in_image (i) (hit:i∈active m) : ∃a,(prepare w).embed a=i := by
    have good:walsh (extended C) i≠0:=correct ▸ (active_iff m i).mp hit
    have m_ : i∈(support C).map (prepare w).embed:=(prepared C).2.2.2.1 ▸ (member _ _).mpr good
    obtain ⟨a,_,ha⟩:=mem_map.mp m_
    exact ⟨a,ha⟩
  obtain ⟨a,rfl⟩:=in_image u um
  obtain ⟨b,rfl⟩:=in_image v vm
  rw [project_embed,project_embed] at eq;rw [eq]

def outputPairs (t s : ℕ) (c : Circuit (Fin w)) := unpack w (Work.circuitExecution t s c).1

theorem output_exact (c : Circuit (Fin w)) (t s : ℕ) (tp : 0<t) (sp : 0<s)
    (cap : (TraceSlices.spectrum (predicate c)).card≤s) :
    ((outputPairs t s c).map Prod.fst).Nodup ∧ (outputPairs t s c).length≤s ∧
    ∀u z,(u,z)∈outputPairs t s c ↔ walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u := by
  obtain ⟨ok,len⟩:=run_exact t s tp sp (extended (predicate c)) ((prepared_card _).le.trans cap)
  rw [outputPairs,Work.from_original]
  exact ⟨unique_unpacked _ _ ok,(by rw [unpack,List.length_map];exact (List.length_filter_le ..).trans len),unpadded _ _ ok⟩

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.output_exact
