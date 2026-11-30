import Paper7.DegreeThreePhysicalLeaves

/-! One fixed ordinary machine performs an entire XOR update from the
public graph file and its two signal labels, including enlargement of
the physical matrices and redirection of every live signal. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

abbrev Old:=Item (fun p:Job=>p.G.M)
abbrev New:=Item (fun _:Job=>14)
abbrev At:=Item (fun p:Job=>p.G.M+14)
abbrev Mark:=Item (fun p:Job=>p.G.L)
def oldKey:=key raw (n:=fun p=>p.G.M)
def newKey:=key raw (n:=fun _=>14)
def atKey:=key raw (n:=fun p=>p.G.M+14)
def markKey:=key raw (n:=fun p=>p.G.L)

theorem active_data:Computes atKey (fun z:At=>[z.1.update.active z.2]):=by
  let f:=fun (p:Job) (e:Fin p.G.M⊕Fin 14)=>[p.enabled e]
  apply apply_ raw (fun p=>p.G.M) (fun _=>14) f (sizeM (host (p:=id) (copy raw).computes))
  · have src:Computes oldKey (raw∘Sigma.fst):=(copy oldKey).computes.first
    have id_:Numbers.N oldKey (fun z:Old=>z.2.val):=(copy oldKey).computes.second
    have h:=and_ (and_ (flag (host src) Sigma.snd id_) (negate (equals id_ (edgeA src)))) (negate (equals id_ (edgeB src)))
    apply h.congr
    intro z;dsimp only [f,enabled,Sum.elim_inl,Function.comp_apply]
    simp only [Fin.val_inj]
    by_cases a:z.2=z.1.a <;>by_cases b:z.2=z.1.b <;>simp [a,b]
  · exact (constant newKey [true]).computes

theorem start_data:Numbers.N atKey (fun z:At=>(z.1.update.src z.2).val):=by
  let f:=fun (p:Job) (e:Fin p.G.M⊕Fin 14)=>tally (finSumFinEquiv (p.srcSum e)).val
  apply apply_ raw (fun p=>p.G.M) (fun _=>14) f (sizeM (host (p:=id) (copy raw).computes))
  · have src:Computes oldKey (raw∘Sigma.fst):=(copy oldKey).computes.first
    exact source_index (host src) Sigma.snd (copy oldKey).computes.second
  · exact start_file (p:=Sigma.fst) (copy newKey).computes.first Sigma.snd (copy newKey).computes.second

theorem end_data:Numbers.N atKey (fun z:At=>(z.1.update.dst z.2).val):=by
  let f:=fun (p:Job) (e:Fin p.G.M⊕Fin 14)=>tally (finSumFinEquiv (p.dstSum e)).val
  apply apply_ raw (fun p=>p.G.M) (fun _=>14) f (sizeM (host (p:=id) (copy raw).computes))
  · have src:Computes oldKey (raw∘Sigma.fst):=(copy oldKey).computes.first
    exact target_index (host src) Sigma.snd (copy oldKey).computes.second
  · exact end_file (p:=Sigma.fst) (copy newKey).computes.first Sigma.snd (copy newKey).computes.second

theorem marked_data:Numbers.N markKey (fun z:Mark=>(z.1.update.signal z.2).val):=by
  have src:Computes markKey (raw∘Sigma.fst):=(copy markKey).computes.first
  have old:=signal_index (host src) Sigma.snd (copy markKey).computes.second
  have size_:=sizeM (host src)
  have h:=chooseN (equals old (edgeA src)) (plus size_ (const markKey 7))
    (chooseN (equals old (edgeB src)) (plus size_ (const markKey 10)) old)
  apply h.congr;intro z;dsimp only [Function.comp_apply,update,signalSum]
  simp only [Fin.val_inj,decide_eq_true_eq]
  split_ifs <;>rfl

theorem original:Computes raw (PhysicalGraph.raw∘update):=by
  have g:=host (p:=id) (copy raw).computes
  exact PhysicalGraph.write update (plus (sizeN g) (const raw 8)) (plus (sizeM g) (const raw 14))
    (sizeL (g:=G) g) active_data start_data end_data marked_data

theorem allowed_result:Computes raw (fun p=>p.update.allowed.raw):=
  original.then_ (PhysicalGraph.allowed_file.reindex update)
theorem matrix:Computes raw (fun p=>table p.update.allowed.cells):=allowed_result.second
end Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.original
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.matrix
