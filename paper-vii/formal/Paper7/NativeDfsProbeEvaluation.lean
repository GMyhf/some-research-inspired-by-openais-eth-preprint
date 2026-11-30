import Paper7.NativeDfsCursorEvaluation
/-! For one actual retained point all consecutive probe ordinals are
evaluated. Each ordinate is the sum over the original screened
addresses of a product of the 64 real child values. All coefficients
remain in the single original extension/jet ring. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf.RingFiles NativeDfsBudget NativeDfsBudget.Masked.Runtime NativeDfsLagrange.Original
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File
open scoped BigOperators

theorem prefix_prod {R:Type*} [CommMonoid R] (v:Fin 64→R):
    prefixValue v 64=∏g,v g:=by
  let at_:=fun j:ℕ=>v ⟨j%64,Nat.mod_lt _ (by decide)⟩
  have h (k:ℕ):prefixValue v k=∏j∈Finset.range k,at_ j:=by
    induction k with
    | zero=>simp [prefixValue]
    | succ k ih=>rw [prefixValue,ih,Finset.prod_range_succ]
  rw [h,Finset.prod_range]
  apply Finset.prod_congr rfl;intro i _
  exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))

def probeValue (v:Visit) (values:Pick v→Fin 64→Work v):Work v:=
  let f:=v.point.bank;let symb:=symbols (labels f.tag) f.d
  ∑a:NativeModeCount.PrintedMenu symb f.d.val f.n f.m,∏g,values (Original.write symb a) g

theorem fullCursor (D:Routine) (v:Visit) (first_:v.q.g=0) (pos:0<v.w) (tail:Word)
    (vals:Pick v→Fin 64→Work v)
    (children:∀a:Pick v,∀g:Fin 64,Evaluation (Allows D)
      (wrap .node (groupChild (ticketFor v pos a) g).source) (block v.q.s.scale v.w v.ell (vals a g))):
    Nonempty (Segment (Allows D) (wrap .cursor (CursorState.mk v 0 (0:Work v) tail).source)
      (cursorDone v (probeValue v vals) tail)):=by
  let f:=v.point.bank;let val:=fun (a:Pick v)=>prefixValue (vals a) 64
  obtain ⟨j,_,last_,early,eqn⟩:=Cursor.original_sum f val
  have steps:=walkCursor D v first_ pos tail vals children j last_ early 0 (Nat.zero_le _)
  have result:accumulated v val j=probeValue v vals:=by
    apply eqn.trans
    apply Finset.sum_congr rfl;intro a _
    exact prefix_prod _
  change Segment (Allows D) _ (cursorDone v (accumulated v val j) tail) at steps
  rw [result] at steps
  exact ⟨steps⟩

structure Probes where
  node:NodePoint
  size_:NativeDfsNetwork.Directory.charge (node.parent.site.V+node.parent.site.H) node.parent.site.E≤
    NativeDfsNetwork.Directory.charge node.parent.rootV node.parent.rootE
  depth:node.parent.site.depth+1<2^node.parent.B
  scaled:node.parent.site.E≤node.parent.site.scale*node.parent.site.scale/2
  pos:0<node.sheet 7

abbrev Probes.N (q:Probes):=q.node.sheet 8
abbrev Probes.ring (q:Probes):=Element q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell
def Probes.visit (q:Probes) (j:Fin q.N):Visit:=⟨⟨q.node,0,q.size_,q.depth⟩,j.val,j.isLt,q.scaled⟩
abbrev Probes.Values (q:Probes):=(j:Fin q.N)→Pick (q.visit j)→Fin 64→q.ring
def Probes.sample (q:Probes) (v:q.Values) (i:ℕ):q.ring:=
  if h:i<q.N then probeValue (q.visit ⟨i,h⟩) (v ⟨i,h⟩) else 0
def Probes.state (q:Probes) (v:q.Values) (tail:Word) (i:ℕ):ProbeCounter:=
  ⟨q.node,i,samples q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell i (q.sample v),tail⟩

theorem probe_at (D:Routine) (r:ProbeCounter):Allows D (wrap .probe r.source) r.out:=⟨0,0,Transfer.stage (2:Fin 9) r⟩
theorem probe_reply (D:Routine) (r:ProbeReply):Allows D (wrap .probeDone r.source) (.advance (wrap .probe r.next.source)):=
  ⟨0,0,Transfer.stage (6:Fin 9) r⟩

def walkProbes (D:Routine) (q:Probes) (tail:Word) (v:q.Values)
    (children:∀j:Fin q.N,∀a:Pick (q.visit j),∀g:Fin 64,Evaluation (Allows D)
      (wrap .node (groupChild (ticketFor (q.visit j) q.pos a) g).source)
      (block q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell (v j a g)))
    (i:ℕ) (hi : i ≤ q.N):
    Segment (Allows D) (wrap .probe (q.state v tail i).source) (wrap .pointDone (q.state v tail q.N).done_):=by
  let p:=q.state v tail i
  have step:=probe_at D p
  by_cases live:i<q.N
  · have lit:p.j<p.z.sheet 8:=live
    rw [ProbeCounter.out,if_pos lit] at step
    let j:Fin q.N:=⟨i,live⟩;let a:=q.visit j
    let u:=Classical.choice (fullCursor D a rfl q.pos p.saved (v j) (children j))
    let got:=block q.node.parent.site.scale (q.node.sheet 7) q.node.parent.ell (q.sample v i)
    let reply:=ProbeReply.mk p got
    have eq:q.sample v i=probeValue a (v j):=dif_pos live
    have dst:cursorDone a (probeValue a (v j)) p.saved=wrap .probeDone reply.source:=by
      change _=wrap .probeDone (Files.pair (block _ _ _ (q.sample v i)) (Files.pair p.z.dimensions p.saved))
      rw [eq];rfl
    change Segment (Allows D) (wrap .cursor p.start) _ at u
    rw [dst] at u
    have add:=probe_reply D reply
    have next:reply.next=q.state v tail (i+1):=by
      unfold ProbeReply.next Probes.state
      rw [partial_samples];rfl
    rw [next] at add
    exact .go step (u.join (.go add (walkProbes D q tail v children (i+1) (by omega))))
  · have done_:i=q.N:=by omega
    subst i
    rw [ProbeCounter.out,if_neg (show ¬p.j<p.z.sheet 8 from live)] at step
    exact .go step (.done _)
termination_by q.N-i

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.fullCursor
#print axioms Paper7.NativeDfsActive.Control.walkProbes
