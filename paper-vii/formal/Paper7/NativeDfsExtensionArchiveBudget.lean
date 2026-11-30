import Paper7.NativeDfsExtensionStamp
import Paper7.NativeDfsExtensionRebook
import Paper7.NativeDfsRootedStorage
/-! Both the geometric history and the actual chosen-field archive stay
polynomial in the original graph and one modulus. The latter appends a single
bounded stamp per ancestor and never duplicates a complete ancestor archive. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Input.source (h:Input g):=Files.pair h.profile.bytes g.source
def Input.board (h:Input g) (C c:ℕ):=Storage.board g C c+h.profile.e
def Input.shadow (_h:Input g):Direct.Problem:=⟨g,fun _ _ _=>0⟩
def Input.initial (h:Input g) (positive:0<g.p):Stop:=⟨History.seed h.shadow,h,rfl,positive⟩
theorem Input.initial_file (h:Input g) (positive:0<g.p):(h.initial positive).frame.file=Files.pair h.profile.bytes g.start.source:=by
  change Files.pair h.profile.bytes (rebookRooted g.start (h.book g.start.node (History.initial g))).source=_
  rw [h.initial_book];rfl

theorem Input.start_return (h:Input g) (positive:0<g.p):(h.initial positive).file=data h.profile.toProfile (NativeNetwork.contraction h.problem):=
  congrArg (data h.profile.toProfile) h.root_result

structure Logged (C c A a B b:ℕ) (x:Stop):Prop where
  geometry:Storage.Logged C c A a x.geo
  archive:(x.input.book x.n x.geo.hist).length≤x.geo.h.g.archive.length+
    x.n.depth*(B*(x.input.board C c+1)^b)

theorem logged_root (h:Input g) (positive:0<g.p) (C c A a B b:ℕ) (cap:g.p≤c*(g.s+1)):
    Logged C c A a B b (h.initial positive):=by
  refine ⟨Storage.seed_logged h.shadow C c A a cap,?_⟩
  change (h.book g.start.node (History.initial g)).length≤g.archive.length+0*_
  rw [h.initial_book,Nat.zero_mul,Nat.add_zero]

theorem Logged.descend {C c A a B b:ℕ}
    (old:∀z:NativeDfsActive.Ticket,(Archive.stamp z.key z.record).length≤A*(Storage.mass z+1)^a)
    (new_:∀z:Ticket,(Archive.stamp z.issued.key z.record).length≤B*(z.mass+1)^b)
    (q:Layer) (seen:Logged C c A a B b q.stop) (legal:Legal q.geo.before)
    (root:RootBounds q.geo.h.g C) (yes:q.geo.on C) (t:q.z.points) (j:Fin (q.q t).N)
    (v:Control.Pick ((q.q t).visit j)) (g:Fin 64):Logged C c A a B b (q.next t j v g):=by
  let z:=(q.geo.link t j v g).z
  let ext:Ticket:=⟨q.field,z,q.input.room z q.sameScale⟩
  have geom:=Storage.collect q.geo C c legal root yes seen.geometry.nominal t j v g
  have budget:ext.mass≤q.input.board C c:=Nat.add_le_add_right geom.2 q.field.e
  have bound: (Archive.stamp z.key ext.record).length≤B*(q.input.board C c+1)^b:=
    (new_ ext).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right budget 1) _))
  refine ⟨Storage.Logged.child old q.geo seen.geometry legal root yes t j v g,?_⟩
  change (q.input.book z.next (History.next q.geo.h.g z q.geo.hist)).length≤
    q.geo.h.g.archive.length+(q.s.depth+1)*(B*(q.input.board C c+1)^b)
  rw [q.input.appended z q.geo.hist ext.within_,List.length_append,Nat.add_mul,Nat.one_mul]
  have earlier:=seen.archive
  change (q.input.book z.q.z.node q.geo.hist).length≤q.geo.h.g.archive.length+q.s.depth*(B*(q.input.board C c+1)^b) at earlier
  exact (Nat.add_le_add earlier bound).trans_eq (Nat.add_assoc ..)

theorem rebooked_size (r:Rooted) (xs:Files.Word):(rebookRooted r xs).source.length≤r.source.length+xs.length:=by
  let dims:=Files.pair (tally r.rootV) (tally r.rootE)
  change (Files.pair dims (Files.pair (tuple r.node.fields) (Files.pair r.node.graph.raw (Files.pair r.node.dir xs)))).length≤
    (Files.pair dims (Files.pair (tuple r.node.fields) (Files.pair r.node.graph.raw (Files.pair r.node.dir r.node.book)))).length+xs.length
  simp only [NativeDfsLeaf.Product.pair_size];omega

theorem root_components (h:Input g):g.source.length≤h.source.length ∧ h.profile.e≤h.source.length:=by
  simp only [Input.source,NativeDfsLeaf.Product.pair_size,BinaryProfile.bytes,List.length_ofFn,Profile.e]
  omega
end Paper7.NativeDfsExtension
