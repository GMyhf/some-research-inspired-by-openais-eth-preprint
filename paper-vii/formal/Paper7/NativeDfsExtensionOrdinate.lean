import Paper7.NativeDfsExtensionChildWord
import Paper7.NativeDfsExtensionMeshValues
import Paper7.NativeDfsHistoryOrdinate
/-! Child contractions, finite menu addressing, and the integral shadow
all use the same original port table. Only the coefficient order varies. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsActive NativeDfsActive.History NativeNetwork NativePackets NativeTiles SelectedRows SelectedPacket ModeLabels NativeDfsBudget
open NativeDfsLeaf NativeDfsLagrange.Original NativeDfsSchedule NativeOrder NativeShadow
open scoped BigOperators
structure Layer where
  geo : History.Level
  input : Input geo.h.g
  sameScale : geo.s.scale=geo.h.g.s
abbrev Layer.z (b : Layer) := b.geo.z
abbrev Layer.s (b : Layer) := b.geo.s
abbrev Layer.q (b : Layer) (t : b.z.points) := b.geo.q t
abbrev Layer.w (b : Layer) (t : b.z.points) := b.geo.w t
abbrev Layer.field (b : Layer) := b.input.profile
abbrev Layer.ring (b : Layer) := Coeff b.field.f 1
abbrev Layer.L (b : Layer) : Placed.Left b.s b.ring := fun v bits=>
  b.input.value b.z.node b.geo.hist (Fin.castAdd b.s.H v) (portTable b.s.x v bits)
abbrev Layer.H (b : Layer) : Placed.Right b.s b.ring := fun v bits=>
  b.input.value b.z.node b.geo.hist (Fin.natAdd b.s.V v) (portTable b.s.y v bits)
abbrev Layer.F (b : Layer) := Placed.pack b.s b.L b.H
abbrev Layer.O (b : Layer) (t : b.z.points) := Placed.owns b.s b.L b.H (Point.layer t)
abbrev Layer.symb (b : Layer) (t : b.z.points) := Placed.syms b.s (Point.layer t)
abbrev Layer.π (b : Layer) (t : b.z.points) := NativeWords.reduce b.ring (b.w t)
abbrev Layer.e (b : Layer) (t : b.z.points) := NativeWordJet.equiv (AdjoinRoot b.field.f) (b.w t) 1
abbrev Layer.φ (b : Layer) (t : b.z.points) := Placed.reduceAt b.field.f (b.w t) 1
def Layer.arg (b : Layer) (i : ℕ) : b.ring := NativeDfsProbe.Integral.liftPoint b.field.f 1 b.field.e i
def Layer.link (b : Layer) (t : b.z.points) (j : Fin (b.q t).N) (a : Control.Pick ((b.q t).visit j)) (g : Fin 64) : Link :=
  ⟨b.geo.h.g,b.input,(b.geo.link t j a g).z,b.geo.hist,b.sameScale⟩
def Layer.values (b : Layer) (t : b.z.points) : Values b.field (b.q t) := fun j a g=>
  let l:=b.link t j a g
  b.input.result l.z.next (History.next b.geo.h.g l.z b.geo.hist)
abbrev Layer.Menu (b:Layer) (t:b.z.points):=NativeModeCount.PrintedMenu (b.symb t) (Point.layer t).val (b.w t-1) b.s.E

attribute [local irreducible] SelectedPacket.value

theorem Layer.factor (b:Layer) (t:b.z.points) (j:Fin (b.q t).N) (c:b.Menu t) (g:Fin 64):
    b.values t j (Original.write (b.symb t) c) g=b.e t
      (SelectedPacket.value (b.O t).tiles (b.symb t) (Point.layer t).isLt t.val (b.π t (b.arg j.val))
        (Placed.retained b.F t (b.O t) (b.π t)) (fromPick (b.symb t) c.val) g):=by
  let l:=b.link t j (Original.write (b.symb t) c) g
  change b.e t (l.π (contraction l.child))=_
  apply congrArg (b.e t)
  apply l.packet_word.trans
  change SelectedPacket.value _ _ _ _ _ _ (Original.address (b.symb t) (Original.write (b.symb t) c).val) g=_
  rw [Placed.written_address];rfl

theorem Layer.ordinate (b:Layer) (t:b.z.points) (j:Fin (b.q t).N):
    sample b.field (b.q t) (b.values t) j.val=b.φ t ((localPoly b.F t).eval (b.arg j.val)):=by
  classical
  have nilp:(2:NativeWords.Word b.ring (b.w t))^(b.w t-1+1)=0:=by
    rw [Nat.sub_add_cancel (b.q t).pos];exact NativeWords.two_zero .. 
  have all_:=Placed.screened b.F t (b.O t) (b.symb t) (Point.layer t).isLt
    (algebraMap TruncatedProbeMenu.Base b.ring) (b.π t) (b.arg j.val)
    (Placed.wire_number b.s b.L b.H) nilp (Placed.printed b.s b.L b.H (Point.layer t))
  rw [sample,dif_pos j.isLt]
  change (∑c:b.Menu t,∏g,b.values t j (Original.write (b.symb t) c) g)=b.e t (b.π t ((localPoly b.F t).eval (b.arg j.val)))
  rw [←all_]
  exact sum_products (b.e t).toRingHom (fun c:b.Menu t=>b.values t j (Original.write (b.symb t) c))
    (fun c g=>SelectedPacket.value (b.O t).tiles (b.symb t) (Point.layer t).isLt t.val (b.π t (b.arg j.val))
      (Placed.retained b.F t (b.O t) (b.π t)) (fromPick (b.symb t) c.val) g) (b.factor t j)

end Paper7.NativeDfsExtension
