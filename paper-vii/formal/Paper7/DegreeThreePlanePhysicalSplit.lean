import Paper7.DegreeThreePhysicalUpdate
import Paper7.DegreeThreeCrossDiamond

/-! A physical crossbar split reads its actual edge slot and rewrites
the complete active and directed endpoint banks. A fresh identity bank
exposes stable numerical addresses for the following operation. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary PhysicalGraph
attribute [local irreducible] Computes Prints
def slots (G:PhysicalGraph):PhysicalGraph:={G with L:=G.M,signal:=id}
theorem slots_file:Computes PhysicalGraph.raw (PhysicalGraph.raw∘slots):=by
  let s:=PhysicalGraph.raw
  have file:Computes s (PhysicalGraph.raw∘id):=(copy s).computes
  have columns:=sizeM file
  have ids:=PhysicalBank.write (fun (g:PhysicalGraph)=>@id (Fin g.M)) columns columns (ordinal s (fun g=>g.M))
  exact (sizeN file).both (columns.both (columns.both ((flags file).both ((sources file).both ((targets file).both ids)))))

structure Split where
  G:PhysicalGraph
  a:Fin G.M
namespace Split
def raw (p:Split):Word:=pair p.G.raw (tally p.a.val)
def srcSum (p:Split):Fin p.G.M⊕Fin 4→Fin p.G.N⊕Fin 2:=
  Sum.elim (fun e=>.inl (p.G.src e)) (Diamond.src p.G.allGraph p.a)
def dstSum (p:Split):Fin p.G.M⊕Fin 4→Fin p.G.N⊕Fin 2:=
  Sum.elim (fun e=>.inl (p.G.dst e)) (Diamond.dst p.G.allGraph p.a)
def enabled (p:Split):Fin p.G.M⊕Fin 4→Bool:=
  Sum.elim (fun e=>p.G.active e && decide (e≠p.a)) (fun _=>true)
def out (p:Split):PhysicalGraph where
  N:=p.G.N+2
  M:=p.G.M+4
  L:=p.G.M+4
  src:=fun e=>finSumFinEquiv (p.srcSum (finSumFinEquiv.symm e))
  dst:=fun e=>finSumFinEquiv (p.dstSum (finSumFinEquiv.symm e))
  active:=fun e=>p.enabled (finSumFinEquiv.symm e)
  signal:=id

abbrev Old:=Item (fun p:Split=>p.G.M)
abbrev New:=Item (fun _:Split=>4)
abbrev At:=Item (fun p:Split=>p.G.M+4)
def oldKey:=key raw (n:=fun p=>p.G.M)
def newKey:=key raw (n:=fun _=>4)
def atKey:=key raw (n:=fun p=>p.G.M+4)
theorem active_file:Computes atKey (fun z:At=>[z.1.out.active z.2]):=by
  let f:=fun (p:Split)(e:Fin p.G.M⊕Fin 4)=>[p.enabled e]
  have g:Computes raw (PhysicalGraph.raw∘G):=(copy raw).computes.first
  apply apply_ raw (fun p=>p.G.M) (fun _=>4) f (sizeM g)
  · have host:Computes oldKey (raw∘Sigma.fst):=(copy oldKey).computes.first
    have ix:Numbers.N oldKey (fun z:Old=>z.2.val):=(copy oldKey).computes.second
    have selected:Numbers.N oldKey (fun z:Old=>z.1.a.val):=host.second
    have file:=and_ (PhysicalGraph.flag (g:=G∘Sigma.fst) host.first Sigma.snd ix) (negate (equals ix selected))
    apply file.congr;intro z
    dsimp only [f,enabled,Sum.elim_inl,Function.comp_apply]
    simp only [Fin.val_inj];by_cases eq:z.2=z.1.a <;>simp [eq]
  · exact (constant newKey [true]).computes

private theorem sources_new (z:New): (finSumFinEquiv (z.1.srcSum (.inr z.2))).val=
    (if z.2=0 then (z.1.G.src z.1.a).val else if z.2=3 then z.1.G.N+1 else z.1.G.N):=by
  rcases z with ⟨p,j⟩;fin_cases j <;>rfl
private theorem targets_new (z:New): (finSumFinEquiv (z.1.dstSum (.inr z.2))).val=
    (if z.2=3 then (z.1.G.dst z.1.a).val else if z.2=0 then z.1.G.N else z.1.G.N+1):=by
  rcases z with ⟨p,j⟩;fin_cases j <;>rfl

theorem source_file:Numbers.N atKey (fun z:At=>(z.1.out.src z.2).val):=by
  let f:=fun (p:Split)(e:Fin p.G.M⊕Fin 4)=>tally (finSumFinEquiv (p.srcSum e)).val
  have g:Computes raw (PhysicalGraph.raw∘G):=(copy raw).computes.first
  apply apply_ raw (fun p=>p.G.M) (fun _=>4) f (sizeM g)
  · exact source_index (g:=G∘Sigma.fst) (copy oldKey).computes.first.first Sigma.snd (copy oldKey).computes.second
  · have src:Computes newKey (raw∘Sigma.fst):=(copy newKey).computes.first
    have ix:Numbers.N newKey (fun z:New=>z.2.val):=(copy newKey).computes.second
    have host:Computes newKey (PhysicalGraph.raw∘G∘Sigma.fst):=src.first
    have n:=sizeN host
    have old:=source_index host (fun z=>z.1.a) src.second
    apply (chooseN (equals ix (const newKey 0)) old (chooseN (equals ix (const newKey 3)) (plus n (const newKey 1)) n)).congr
    intro z;unfold f;rw [sources_new];rcases z with ⟨p,j⟩;fin_cases j <;>rfl
theorem target_file:Numbers.N atKey (fun z:At=>(z.1.out.dst z.2).val):=by
  let f:=fun (p:Split)(e:Fin p.G.M⊕Fin 4)=>tally (finSumFinEquiv (p.dstSum e)).val
  have g:Computes raw (PhysicalGraph.raw∘G):=(copy raw).computes.first
  apply apply_ raw (fun p=>p.G.M) (fun _=>4) f (sizeM g)
  · exact target_index (g:=G∘Sigma.fst) (copy oldKey).computes.first.first Sigma.snd (copy oldKey).computes.second
  · have src:Computes newKey (raw∘Sigma.fst):=(copy newKey).computes.first
    have ix:Numbers.N newKey (fun z:New=>z.2.val):=(copy newKey).computes.second
    have host:Computes newKey (PhysicalGraph.raw∘G∘Sigma.fst):=src.first
    have n:=sizeN host
    have old:=target_index host (fun z=>z.1.a) src.second
    apply (chooseN (equals ix (const newKey 3)) old (chooseN (equals ix (const newKey 0)) n (plus n (const newKey 1)))).congr
    intro z;unfold f;rw [targets_new];rcases z with ⟨p,j⟩;fin_cases j <;>rfl

theorem original:Computes raw (PhysicalGraph.raw∘out):=by
  have host:Computes raw (PhysicalGraph.raw∘G):=(copy raw).computes.first
  have e:=plus (sizeM host) (const raw 4)
  exact PhysicalGraph.write out (plus (sizeN host) (const raw 2)) e e active_file source_file target_file
    (ordinal raw (fun p=>p.G.M+4))
end Split
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Split.original
