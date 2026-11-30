import Paper7.NativeDfsSavedRecordSize
import Paper7.NativeDfsCountedHistory
/-! Width and archive induction along actual physically issued children.
Root precision and jet length remain separate throughout. The immutable
creation archive grows additively in the number of ancestors. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation
open NativeDfsActive.History NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation

abbrev R (g:OriginalGraph):=g.source.length
def board (g:OriginalGraph) (C c:ℕ):=(1000+Rate.front C c)*(R g+1)^4

theorem root_fields (g:OriginalGraph):g.V≤R g ∧ g.H≤R g ∧ g.E≤R g ∧ g.s≤R g ∧ g.delta≤R g ∧ g.p≤R g ∧ g.ell≤R g:=
  ⟨Direct.OriginalGraph.field_size g 1,Direct.OriginalGraph.field_size g 2,Direct.OriginalGraph.field_size g 0,
   Direct.OriginalGraph.field_size g 3,Direct.OriginalGraph.field_size g 4,Direct.OriginalGraph.field_size g 5,Direct.OriginalGraph.field_size g 6⟩

theorem vertex_budget (g:OriginalGraph):Directory.charge (g.V+g.H) g.E≤38*R g:=by
  obtain ⟨v,h,e,_⟩:=root_fields g;unfold Directory.charge;omega

theorem archive_root (g:OriginalGraph):g.archive.length≤(38*R g+2)*(3*R g+2):=by
  have cap:=vertex_budget g;have wp: g.p≤R g:=Direct.OriginalGraph.field_size g 5
  have data:g.descriptor.length≤R g:=by unfold R OriginalGraph.source;rw [Product.pair_size,Product.pair_size];omega
  unfold OriginalGraph.archive;rw [stamp_length,CircuitEncoding.Code.field_length]
  apply Nat.mul_le_mul
  · change Directory.charge (g.V+g.H) g.E+1+1≤_;omega
  · change (false::Files.pair (Files.tally g.p) g.descriptor).length≤_;rw [List.length_cons,Product.pair_size];simp only [Files.tally,List.length_replicate];omega

structure Issued (g:OriginalGraph) (C c:ℕ) (z:Ticket):Prop where
  scale:z.q.s.scale=g.s
  degree:z.q.s.delta=g.delta
  precision:z.w≤Rate.front C c*(g.s+1)^4

structure Logged (C c A e:ℕ) (a:Leaf):Prop where
  nominal:a.Capped C c
  precision:a.n.p≤a.h.g.p+Rate.front C c*(a.h.g.s+1)^4
  bank:a.n.book.length≤a.h.g.archive.length+a.n.depth*(A*(board a.h.g C c+1)^e)
  stored:∀i z,a.hist.site i=.packet z→Issued a.h.g C c z

theorem seed_logged (h:Direct.Problem) (C c A e:ℕ) (cap:h.g.p≤c*(h.g.s+1)):Logged C c A e (seed h):=by
  refine ⟨Rate.initial _ _ _ _ _ cap,Nat.le_add_right ..,?_,?_⟩
  · change h.g.archive.length≤h.g.archive.length+0*_;simp only [Nat.zero_mul,Nat.add_zero,Nat.le_refl]
  · intro i z impossible;cases impossible

theorem collect (b:Level) (C c:ℕ) (legal:Legal b.before) (root:RootBounds b.h.g C) (yes:b.on C)
    (cap:b.before.Capped C c) (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):
    let z:=(b.link t j a g).z
    Issued b.h.g C c z ∧ mass z≤board b.h.g C c:=by
  let z:=(b.link t j a g).z;let h:=b.h.g;let N:=R h
  have sc:b.s.scale=h.s:=legal.bounds.scale
  have dg:b.s.delta=h.delta:=legal.bounds.delta
  have width:z.w≤Rate.front C c*(b.s.scale+1)^4:=Rate.bounded_nominal (b.high C yes) b.s.active (b.path C legal root) cap t
  have new_:Issued h C c z:=⟨sc,dg,sc ▸ width⟩
  refine ⟨new_,?_⟩
  have vv:=root_fields h
  have charge:b.s.depth+Directory.charge (b.s.V+b.s.H) b.s.E≤Directory.charge (h.V+h.H) h.E:=legal.bounds.charge
  have start:=vertex_budget h
  have B_:z.q.z.B=Directory.charge (h.V+h.H) h.E+1:=legal.bounds.width
  have jet:z.visit.ell=h.ell:=legal.bounds.ell
  have ns:h.s≤N:=vv.2.2.2.1;have jl:h.ell≤N:=vv.2.2.2.2.2.2
  have wp:z.w≤Rate.front C c*(N+1)^4:=new_.precision.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ns 1) 4))
  have pos:N+1≤(N+1)^4:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.zero_lt_succ N) (by decide:1≤4)
  have geom:b.s.E+b.s.V+b.s.H≤38*N:=by unfold Directory.charge at charge;change _≤38*N at start;omega
  have Bcap:z.q.z.B≤38*N+1:=by rw [B_];omega
  change b.s.E+b.s.V+b.s.H+b.s.scale+z.w+z.visit.ell+z.q.z.B≤(1000+Rate.front C c)*(N+1)^4
  rw [sc,jet,Nat.add_mul];omega

theorem Logged.child {C c A e:ℕ} (stamp:∀z:Ticket,(Archive.stamp z.key z.record).length≤A*(mass z+1)^e)
    (b:Level) (seen:Logged C c A e b.before) (legal:Legal b.before) (root:RootBounds b.h.g C) (yes:b.on C)
    (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):
    Logged C c A e (b.link t j a g).site:=by
  let z:=(b.link t j a g).z
  obtain ⟨issued,mass_⟩:=collect b C c legal root yes seen.nominal t j a g
  refine ⟨b.descendCap C c legal root yes seen.nominal t j a g,issued.precision.trans (Nat.le_add_left ..),?_,?_⟩
  · have old:=seen.bank
    have added: (Archive.stamp z.key z.record).length≤A*(board b.h.g C c+1)^e:=
      (stamp z).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right mass_ 1) _))
    change (b.z.book++Archive.stamp z.key z.record).length≤b.h.g.archive.length+(b.s.depth+1)*(A*(board b.h.g C c+1)^e) 
    change b.z.book.length≤b.h.g.archive.length+b.s.depth*(A*(board b.h.g C c+1)^e) at old
    rw [List.length_append,Nat.add_mul,Nat.one_mul];omega
  · intro i v h
    change setAt b.hist.site (b.s.depth+1) (.packet z) i=.packet v at h
    unfold setAt at h;split at h
    · cases h;exact issued
    · exact seen.stored i v h

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.Logged.child
