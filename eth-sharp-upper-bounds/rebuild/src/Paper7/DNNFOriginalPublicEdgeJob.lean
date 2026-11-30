import Paper7.DNNFOriginalPublicEdgeWindows

/-! Each real edge job reads the actually routed child and parent
names. Its two charged passes compute both persistent banks at the
addresses used by all later jobs. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins StableFilter

set_option maxRecDepth 8192

def RoutedAt (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (w : ℕ) (mem : ℤ→Bool):=
  ∀i<Operand.rowCount (postorder s).length w,
    BankAt mem (rowBank (g.output.eval v) w (addressWidth m) i) w (Side.child.coordinates s w i) ∧
    BankAt mem (rowBank (g.parents.eval v) w (addressWidth m) i) w (Side.parent.coordinates s w i)

theorem external_ports {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w)
    (i : ℕ) (ri:i<Operand.rowCount (postorder s).length w) (seed old : ℤ→Bool) (routed_ : RoutedAt g v s w seed)
    (keep:agree (g.afterBanks.eval v) old seed) :
    let c:=rowBank (g.output.eval v) w (addressWidth m) i
    let p:=rowBank (g.parents.eval v) w (addressWidth m) i
    (location c (addressWidth m) w≤g.afterBanks.eval v ∧ BankAt old c w (Coordinates.listing (Equiv.refl _) (edgeSet .child s w i)).values) ∧
    (location p (addressWidth m) w≤g.afterBanks.eval v ∧ BankAt old p w (Coordinates.listing (Equiv.refl _) (edgeSet .parent s w i)).values):=by
  have le:g.parents.eval v≤g.afterBanks.eval v:=Nat.le_add_right ..
  have lo:=(bank_end g geo g.output i ri).trans le
  have hi:=bank_end g geo g.parents i ri
  obtain ⟨x,y⟩:=routed_ i ri
  have ca:=StableFilter.transfer _ seed old _ _ _ lo (fun k hk=>(keep k hk).symm) x
  have pa:=StableFilter.transfer _ seed old _ _ _ hi (fun k hk=>(keep k hk).symm) y
  exact ⟨⟨lo,chosen_list s _ ▸ ca⟩,⟨hi,chosen_list s _ ▸ pa⟩⟩

theorem pair_destinations {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (i h : ℕ) :
    let e:=extend (extend v i) h
    let a:=addressWidth m
    let b:=windowAt (g.afterBanks.eval v) w a (i*(w+1)+h)
    (outputTerm g.pairBase g.width.up.up g.digits.up.up).eval e=storedAt b w a ∧
    (outputTerm (endTerm g.pairBase g.width.up.up g.digits.up.up) g.width.up.up g.digits.up.up).eval e=storedAt (b+span w a) w a:=by
  let e:=extend (extend v i) h
  have r:=pair_addresses g geo i h
  dsimp only at r ⊢
  have one:=bounds g.pairBase g.width.up.up g.digits.up.up e
  have two:=bounds (endTerm g.pairBase g.width.up.up g.digits.up.up) g.width.up.up g.digits.up.up e
  rw [one.2,two.2,one.1]
  simp only [e,Term.lifted,geo.width,geo.digits,r.2.2,storedAt,span,and_self]

theorem edge_job {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (i h : ℕ) (ri:i<Operand.rowCount (postorder s).length w) (stage:h≤w) (seed old : ℤ→Bool)
    (cache : RoutedAt g v s w seed) (keep:agree (g.afterBanks.eval v) old seed) :
    let b:=windowAt (g.afterBanks.eval v) w (addressWidth m) (i*(w+1)+h)
    let out:=rows 0 old (g.pairJob.rows (extend (extend v i) h))
    agree b out old ∧ ResultAt out s w i h b:=by
  let e:=extend (extend v i) h
  let C:=edgeSet .child s w i
  let P:=edgeSet .parent s w i
  have aw:g.digits.up.up.eval e=addressWidth m:=by rw [Term.lifted,Term.lifted,geo.digits]
  have ww:g.width.up.up.eval e=w:=by rw [Term.lifted,Term.lifted,geo.width]
  have hh:(Term.var (Fin.last (d+1))).eval e=h:=by simp [e,Term.eval,extend]
  obtain ⟨x,y,b⟩:=pair_addresses g geo i h
  obtain ⟨⟨lo,child⟩,⟨hi,parent⟩⟩:=external_ports g geo i ri seed old cache keep
  have lower:g.afterBanks.eval v≤g.pairBase.eval e:=by rw [b];exact Nat.le_add_right ..
  have run_:=normalized (g.sourceBank .child) (g.sourceBank .parent) g.pairBase g.width.up.up g.digits.up.up
    (.var (Fin.last (d+1))) e old C P aw (by rw [hh,ww];exact stage)
    (by rw [ww];exact chosen_width s F w good _) (by rw [ww];exact chosen_width s F w good _)
    (by rw [ww,x];exact child) (by rw [ww,y];exact parent)
    (by rw [x,aw,ww];exact lo.trans lower) (by rw [y,aw,ww];exact hi.trans lower)
  obtain ⟨diff,remain_,prefix_⟩:=run_
  obtain ⟨ad,ar⟩:=pair_destinations g geo i h
  dsimp only at x y b ad ar ⊢
  change agree _ (rows 0 old (g.pairJob.rows e)) old ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [←b];exact prefix_
  · rw [ad,ww] at diff;exact diff
  · rw [ar,ww,hh] at remain_;exact remain_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.edge_job
