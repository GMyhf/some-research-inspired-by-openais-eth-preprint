import Paper7.MainUniformLabelChoice
import Paper7.RegionDeploymentSources

/-! A single ordinary machine executes all greedy key assignments
on the numeric four-slot table. The bounded state contains the
original file, a unary counter and its current fixed-width label bank. -/
noncomputable section
namespace Paper7.MainUniform.Labels.Table
open NativeDfsControl NativeDfsControl.Files Numbers MainConditional
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def frame (c:Table) (j:ℕ):Word:=pair c.file (pair (tally j) (c.state (c.history j)))
abbrev Live:=Σc:Table,Fin c.keys
def current (a:Live):Word:=frame a.1 a.2.val
def partial_ (a:Live):=a.1.history a.2.val
abbrev Candidate:=Σa:Live,Fin a.1.words
def query (v:Candidate):Word:=pair (current v.1) (tally v.2.val)

theorem trial_cost:N query (fun v=>v.1.1.fee (partial_ v.1) v.1.2 v.2):=by
  let C:=fun q:Candidate=>q.1.1
  let p:=fun q:Candidate=>partial_ q.1
  let i:=fun q:Candidate=>q.1.2
  let word:=fun q:Candidate=>q.2
  have src:Computes query query:=(copy query).computes
  have original_:Computes query (fun q=>(C q).file):=src.first.first
  have old:Computes query (fun q=>(C q).state (p q)):=src.first.second.second
  have at_:N query (fun q=>(i q).val):=src.first.second.first
  have w:N query (fun q=>(word q).val):=src.second
  have updated:=changed query C p i word original_ old at_ w
  let job:=fun q:Candidate=>(⟨C q,Function.update (p q) (i q) (some (word q))⟩:Assigned)
  exact (original_.both updated).then_ (Labels.score.reindex job)

theorem step:Computes current (fun z=>decide (z.2.val+1=z.1.keys)::frame z.1 (z.2.val+1)):=by
  let src:Computes current current:=(copy current).computes
  let keep:Computes current (file∘Sigma.fst):=src.first
  have old:Computes current (fun z=>z.1.state (partial_ z)):=src.second.second
  have j_:N current (fun z=>z.2.val):=src.second.first
  have count:N current (fun z=>z.1.keys):=ix _ Sigma.fst keep 0
  have w:N current (fun z=>z.1.words):=ix _ Sigma.fst keep 1
  have best_:N current (fun z=>(z.1.pick (partial_ z) z.2).val):=Minimum.computed current _ _ (fun z=>z.1.positive) w trial_cost
  have fresh:=changed current Sigma.fst partial_ Sigma.snd (fun z=>z.1.pick (partial_ z) z.2) keep old j_ best_
  have inc:=plus j_ (const current 1)
  have flag:=equals inc count
  apply (flag.append (keep.both (inc.both fresh))).congr;intro z
  simp only [frame,history,dif_pos z.2.isLt,partial_,next,Function.comp_apply]
  rfl

theorem dims_fit (c:Table) (j:Fin 4):c.dims j≤c.file.length:=by
  have h:=RegionHierarchy.Deployment.tuple_charge c.dims j
  rw [file,NativeDfsLeaf.Product.pair_size];omega

theorem state_size (c:Table) (j:ℕ) (h:j≤c.keys):(frame c j).length≤8*(c.file.length+1)^2:=by
  have k:c.keys≤c.file.length:=dims_fit c 0
  have w:c.words≤c.file.length:=dims_fit c 1
  have area:=Nat.mul_le_mul k w
  simp only [frame,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,state,bank_size]
  nlinarith only [h,k,area]

theorem compiled:Computes Table.file (fun c=>c.state (fun v=>some (c.labels v))):=by
  have loop:=Loops.bounded Table.file (fun c=>c.state (c.history c.keys)) (fun c=>c.keys) frame
    keypos 8 2 state_size 1 1 (fun c=>by simpa only [Nat.one_mul,pow_one] using (dims_fit c 0).trans (Nat.le_succ _))
    ((copy Table.file).both ((constant _ []).both initial)) (copy _).second.second step
  apply loop.congr;intro c;rw [show c.history c.keys=(fun v=>some (c.labels v)) from funext (final_state c)]

end Paper7.MainUniform.Labels.Table
#print axioms Paper7.MainUniform.Labels.Table.step
#print axioms Paper7.MainUniform.Labels.Table.compiled
