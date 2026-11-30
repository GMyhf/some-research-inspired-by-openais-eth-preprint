import Paper7.NativeDfsHistoryWord
import Paper7.NativeDfsMeshEvaluation
/-! The actual sum produced at each ordinate evaluates the original
parent polynomial. Its factors are the whole contractions of the
child graphs recovered from this same parent archive. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeNetwork NativePackets NativeTiles SelectedRows SelectedPacket ModeLabels NativeDfsBudget
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLagrange.Original NativeDfsSchedule PermissionModulusSchedule
open NativeOrder NativeShadow
open scoped BigOperators

structure Level where
  h:Direct.Problem
  mesh:Control.Mesh
  scale:Placed.Scale mesh.p.site
  hist:Trace h.g mesh.p.node
  ok:Consistent h.g mesh.p.node hist

abbrev Level.z (b:Level):=b.mesh.p
abbrev Level.s (b:Level):=b.z.site
abbrev Level.ring (b:Level):=Integral b.s.scale b.z.ell
abbrev Level.L (b:Level):Placed.Left b.s b.ring:=fun v bits=>
  value b.h b.z.node b.hist b.ok (Fin.castAdd b.s.H v) (portTable b.s.x v bits)
abbrev Level.H (b:Level):Placed.Right b.s b.ring:=fun h bits=>
  value b.h b.z.node b.hist b.ok (Fin.natAdd b.s.V h) (portTable b.s.y h bits)
abbrev Level.F (b:Level):=Placed.pack b.s b.L b.H
abbrev Level.O (b:Level) (t:b.z.points):=Placed.owns b.s b.L b.H (Point.layer t)
abbrev Level.symb (b:Level) (t:b.z.points):=Placed.syms b.s (Point.layer t)
abbrev Level.q (b:Level) (t:b.z.points):=b.mesh.probes t
abbrev Level.w (b:Level) (t:b.z.points):=(b.q t).node.sheet 7
abbrev Level.π (b:Level) (t:b.z.points):=NativeWords.reduce b.ring (b.w t)
abbrev Level.e (b:Level) (t:b.z.points):=NativeWordJet.equiv (AdjoinRoot (PermissionModulusLift.lifted b.s.scale)) (b.w t) b.z.ell
abbrev Level.φ (b:Level) (t:b.z.points):=Placed.reduceAt (PermissionModulusLift.lifted b.s.scale) (b.w t) b.z.ell
def Level.arg (b:Level) (i:ℕ):b.ring:=NativeDfsProbe.Integral.liftPoint
  (PermissionModulusLift.lifted b.s.scale) b.z.ell (degree b.s.scale) i
def Level.link (b:Level) (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):Link:=
  ⟨b.h,(Control.ticketFor ((b.q t).visit j) (b.q t).pos a).change g,b.hist,b.ok⟩
def Level.values (b:Level):b.mesh.Values:=fun t j a g=>(b.link t j a g).site.result

abbrev Level.Menu (b:Level) (t:b.z.points):=NativeModeCount.PrintedMenu (b.symb t) (Point.layer t).val (b.w t-1) b.s.E

attribute [local irreducible] PermissionModulusLift.lifted SelectedPacket.value

theorem Level.factor (b:Level) (t:b.z.points) (j:Fin (b.q t).N) (c:b.Menu t) (g:Fin 64):
    b.values t j (Original.write (b.symb t) c) g=b.e t
      (SelectedPacket.value (b.O t).tiles (b.symb t) (Point.layer t).isLt t.val (b.π t (b.arg j.val))
        (Placed.retained b.F t (b.O t) (b.π t)) (fromPick (b.symb t) c.val) g):=by
  let l:=b.link t j (Original.write (b.symb t) c) g
  change b.e t (l.π (contraction l.site.network))=_
  apply congrArg (b.e t)
  apply l.packet_word.trans
  change SelectedPacket.value _ _ _ _ _ _ (Original.address (b.symb t) (Original.write (b.symb t) c).val) g=_
  rw [Placed.written_address];rfl

theorem sum_products {R S I J:Type} [CommRing R] [CommRing S] [Fintype I] [Fintype J]
    (φ:R→+*S) (x:I→J→S) (y:I→J→R) (f:∀i j,x i j=φ (y i j)):
    (∑i,∏j,x i j)=φ (∑i,∏j,y i j):=by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _=>f i j)

theorem Level.ordinate (b:Level) (t:b.z.points) (j:Fin (b.q t).N):
    (b.q t).sample (b.values t) j.val=b.φ t ((localPoly b.F t).eval (b.arg j.val)):=by
  classical
  have nilp:(2:NativeWords.Word b.ring (b.w t))^(b.w t-1+1)=0:=by
    rw [Nat.sub_add_cancel (b.q t).pos];exact NativeWords.two_zero .. 
  have all_:=Placed.screened b.F t (b.O t) (b.symb t) (Point.layer t).isLt
    (algebraMap TruncatedProbeMenu.Base b.ring) (b.π t) (b.arg j.val)
    (Placed.wire_number b.s b.L b.H) nilp (Placed.printed b.s b.L b.H (Point.layer t))
  rw [Control.Probes.sample,dif_pos j.isLt]
  change (∑c:b.Menu t,∏g,b.values t j (Original.write (b.symb t) c) g)=b.e t (b.π t ((localPoly b.F t).eval (b.arg j.val)))
  rw [←all_]
  exact sum_products (b.e t).toRingHom (fun c:b.Menu t=>b.values t j (Original.write (b.symb t) c))
    (fun c g=>SelectedPacket.value (b.O t).tiles (b.symb t) (Point.layer t).isLt t.val (b.π t (b.arg j.val))
      (Placed.retained b.F t (b.O t) (b.π t)) (fromPick (b.symb t) c.val) g) (b.factor t j)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Level.ordinate
