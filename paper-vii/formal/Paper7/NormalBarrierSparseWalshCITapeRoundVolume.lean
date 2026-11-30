import Paper7.NormalBarrierSparseWalshCITapeLiveModel
import Paper7.NormalBarrierSparseWalshCITapeStageIndex

/-! The retained model and measured bank fit a single copy of the bin
volume times a source polynomial at every iteration. Expansion itself
implies that the number of bins dominates the clipped sparsity. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.RoundVolume
open QuadraticVerifier QuotientRecovery Storage Condenser TapeSeed MomentRows SparseRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation MainUniform MainUniform.Numbers
open ReductionLanguages
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
theorem cap (p:Origin) (t:ℕ) (tp:0<t) (sp:0<p.s):p.k≤2*(2^(p.B t)) := by
  obtain ⟨loss,ld,expand⟩:=TapeSeed.expanded p t tp sp
  let q:=2^(p.degree t);let n:=2^(p.B t)
  have size:p.k≤(Finset.univ:Finset (X p.v)).card:=by rw [Finset.card_univ,card_cube];exact min_le_right ..
  obtain ⟨S,_,card⟩:=Finset.exists_subset_card_eq size
  have h:=expand S (by rw [card];omega)
  have limit: (visited (fun i x=>maps (p.lib t) i x) S).card≤q*n:=by
    apply Finset.card_le_univ _ |>.trans_eq
    rw [Fintype.card_prod,Fintype.card_fin,card_cube];rfl
  rw [card] at h
  have lo:(q-loss)*p.k≤q*n:=h.trans limit
  have twice:q≤2*(q-loss):=by dsimp only [q];omega
  have big:q*p.k≤q*(2*n):=calc
    _≤(2*(q-loss))*p.k:=Nat.mul_le_mul_right _ twice
    _=2*((q-loss)*p.k):=Nat.mul_assoc ..
    _≤2*(q*n):=Nat.mul_le_mul_left 2 lo
    _=_:=by ring
  exact Nat.le_of_mul_le_mul_left big (Nat.two_pow_pos _)
def contents (left right:List Word):=left.map (MarkedRows.tagged false)++right.map (MarkedRows.tagged true)
theorem packet (a b:List Word):MarkedRows.packet a b=Scratch.Map.records (contents a b):=by
  simp only [MarkedRows.packet,MarkedRows.stream,contents,Scratch.Map.records,List.flatMap_append]
theorem cells (rs:List Word) (M:ℕ) (fit:∀r∈rs,r.length≤M):(Scratch.Map.records rs).length≤rs.length*(2*M+1) := by
  induction rs with
  | nil=>simp [Scratch.Map.records]
  | cons r rs ih=>
    have hd:=fit r (by simp);have tail:=ih (fun j h=>fit j (List.mem_cons_of_mem _ h))
    change (Scratch.Map.record r++Scratch.Map.records rs).length≤_
    rw [List.length_append,List.length_cons,Nat.add_mul,one_mul];simp only [Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton];omega
theorem compact {α:Type} {src:α→Word} {a b:α→List Word} (l:MarkedRows.compact src a) (r:MarkedRows.compact src b):
    MarkedRows.compact src (fun i=>contents (a i) (b i)) := by
  have h:=MarkedRows.splitSmall l r true
  have e (i:α):(MarkedRows.labels (a i) (b i)).map (MarkedRows.split true).row=contents (a i) (b i):=by
    simp only [MarkedRows.labels,List.map_append,List.map_map,contents];rfl
  rw [funext e] at h;exact h
def ModelRows (m:Model) (t:ℕ):=contents (m.state t).bankRows (m.state t).modelRows
theorem format (m:Model) (t:ℕ):m.input t=Scratch.Map.records (ModelRows m t):=packet _ _
theorem small (t:ℕ) (tp:0<t):MarkedRows.compact Model.source (fun m=>ModelRows m t) := by
  obtain ⟨x,y⟩:=ResidualRows.short_ t tp
  exact compact (LinearPipeline.compactIndex x (fun m:Model=>m.state t)) (LinearPipeline.compactIndex y (fun m:Model=>m.state t))
theorem bankCount {t:ℕ} (b:VectorRows.Bank t):b.order.length=seeds b.p t*(masks b.p*2^(b.p.B t)):=by
  rw [←List.toFinset_card_of_nodup b.unique,VectorRows.complete,Finset.card_univ]
  change Fintype.card (Fin (seeds b.p t)×Fin (masks b.p)×Fin (2^(b.p.B t)))=_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
theorem count (m:Model) (t:ℕ) (tp:0<t):(ModelRows m t).length≤2^(m.p.B t)*(seeds m.p t*masks m.p+2) := by
  let base:=VectorRows.observed m.p t
  have cnt:base.order.length=seeds m.p t*(masks m.p*(2^(m.p.B t))):=bankCount base
  have model_:m.xs.length≤2*(2^(m.p.B t)):=m.short.trans (cap m.p t tp m.positive)
  change ((m.state t).bankRows.map _++(m.state t).modelRows.map _).length≤_
  simp only [List.length_append,List.length_map,ResidualRows.State.bankRows,ResidualRows.State.modelRows,ResidualRows.State.terms]
  change base.order.length+m.xs.length≤_
  rw [cnt,Nat.mul_add];exact Nat.add_le_add (le_of_eq (by ring)) (by simpa only [Nat.mul_comm] using model_)
theorem original (t:ℕ) (tp:0<t):∃A e:ℕ,∀m:Model,(m.input t).length≤2^(m.p.B t)*(A*(m.source.length+1)^e) := by
  obtain ⟨C,c,bounds⟩:=small t tp
  have held:Computes Model.source (Origin.source∘Model.p):=(Files.copy Model.source).computes
  obtain ⟨_,q,f,_,_⟩:=MomentRows.dims t tp held
  obtain ⟨G,g,gcost⟩:=LinearPipeline.shortNat (plus (mul q f) (const Model.source 2))
  have fee:PolyBound (fun n=>G*(n+1)^g*(2*(C*(n+1)^c)+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,large⟩:=fee
  refine ⟨A,e,?_⟩;intro m;rw [format]
  have vol:=cells (ModelRows m t) _ (bounds m)
  have n:seeds m.p t*masks m.p+2≤G*(m.source.length+1)^g:=gcost m
  calc
    _≤(2^(m.p.B t)*(G*(m.source.length+1)^g))*(2*(C*(m.source.length+1)^c)+1):=
      vol.trans (Nat.mul_le_mul_right _ ((count m t tp).trans (Nat.mul_le_mul_left _ n)))
    _≤_:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (large m.source.length)
end Paper7.NormalBarrier.SparseWalshCI.RoundVolume
#print axioms Paper7.NormalBarrier.SparseWalshCI.RoundVolume.original

