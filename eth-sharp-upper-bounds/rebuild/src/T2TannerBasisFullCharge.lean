import T2TannerBasisCompleteRate02
import T2TannerBasisCharged

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.PhysicalGreedy

structure ActualTannerSearchBudget where
  core : ActualTannerInnerBudget
  A : Nat
  a : Nat
  L : Nat
  b : Nat
  X : Nat
  x : Nat
  C : Nat
  e : Nat
  K : Nat
  h : Nat
  Y : Nat
  y : Nat

def ActualTannerSearchBudget.clock (r : ActualTannerSearchBudget)
    (f : SearchSource TannerLeaf) (s : TannerLeaf) (point : Word) (inner : PackedInner) :=
  let prep := r.A*(point.length+1)^r.a
  let T := prep+1+r.core.clock inner.state inner.seed.source+1+r.L*2^r.b
  let states := fun j=>(f.state s j).encode
  let sigma := 6*f.rw s+4+(f.dataFields s).2.length+4
  let fixed := r.K*((states 0).length+(states (f.limit s)).length+1)^r.h
  let setup := r.X*((f.src s).length+1)^r.x
  let each := r.C*(sigma+4)^r.e
  let retire := r.Y*((f.endBank s).encode.length+1)^r.y
  setup+1+fixed+f.limit s*(116*(sigma+1)+28*(each+T))+1+retire

def ActualTannerSearchBudget.space (r : ActualTannerSearchBudget)
    (f : SearchSource TannerLeaf) (s : TannerLeaf) (point : Word) (inner : PackedInner) :=
  let prep := r.A*(point.length+1)^r.a
  let W := max (max prep (r.core.space inner.state inner.seed.source)) (r.L*2^r.b)
  let states := fun j=>(f.state s j).encode
  let sigma := 6*f.rw s+4+(f.dataFields s).2.length+4
  let fixed := r.K*((states 0).length+(states (f.limit s)).length+1)^r.h
  let setup := r.X*((f.src s).length+1)^r.x
  let each := r.C*(sigma+4)^r.e
  let retire := r.Y*((f.endBank s).encode.length+1)^r.y
  max (max setup (max fixed (116*(sigma+1)+16*(each+W)))) retire

def actualGraphReference (k : Nat) (s : TannerLeaf) : OuterPoint k false :=
  canonicalGraphPoint k s ⟨0,Nat.two_pow_pos _⟩

def actualLocalReference (k : Nat) (s : TannerLeaf) : OuterPoint k true :=
  canonicalLocalPoint k s ⟨0,Nat.two_pow_pos _⟩

def ActualTannerSearchBudget.graphTime (r : ActualTannerSearchBudget) (k : Nat) (s : TannerLeaf) :=
  let p := actualGraphReference k s
  r.clock (canonicalGraphSearch k) s p.input p.graphInner.packed

def ActualTannerSearchBudget.graphSpace (r : ActualTannerSearchBudget) (k : Nat) (s : TannerLeaf) :=
  let p := actualGraphReference k s
  r.space (canonicalGraphSearch k) s p.input p.graphInner.packed

def ActualTannerSearchBudget.localTime (r : ActualTannerSearchBudget) (k : Nat) (s : TannerLeaf) :=
  let p := actualLocalReference k s
  r.clock (canonicalLocalSearch k) s p.input p.localInner.packed

def ActualTannerSearchBudget.localSpace (r : ActualTannerSearchBudget) (k : Nat) (s : TannerLeaf) :=
  let p := actualLocalReference k s
  r.space (canonicalLocalSearch k) s p.input p.localInner.packed

/-- One fixed actual machine at each k, with both native rank searches and
the original shortened matrix exporter charged on that execution. Input
has canonical leaf bytes and the measured ABI output width only. -/
theorem actual_measured_charged_basis (k : Nat) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ G L : ActualTannerSearchBudget,
    ∃ A a B b C c V v : Nat, ∀ s : BasisLauncher k,
      let h := canonicalWitness k s.leaf
      let P := A*((leafWire s.leaf).length+h.graphBytes.length+1)^a
      let Q := B*(h.leafGraph.length+h.localBytes.length+1)^b
      let R := C*(s.raw.length+h.raw.length+1)^c
      let S := V*(s.prep.raw.length+1)^v
      ∃ u ≤ R+(P+G.graphTime k s.leaf+1+(Q+L.localTime k s.leaf))+1+S,
        FileCall.Returns Z z (Fields.word s.raw) (Fields.word s.result) u
          (max (R+max (P+G.graphSpace k s.leaf) (Q+L.localSpace k s.leaf)) S) := by
  obtain ⟨D,d,RG,Ag,ag,Lg,bg,Xg,xg,Cg,eg,Kg,hg,Yg,yg,graph⟩ :=
    actual_graph_complete_rate k
  obtain ⟨E,e,RL,Al,al,Ll,bl,Xl,xl,Cl,el,Kl,hl,Yl,yl,local_⟩ :=
    actual_local_complete_rate k
  let G : ActualTannerSearchBudget := ⟨RG,Ag,ag,Lg,bg,Xg,xg,Cg,eg,Kg,hg,Yg,yg⟩
  let L : ActualTannerSearchBudget := ⟨RL,Al,al,Ll,bl,Xl,xl,Cl,el,Kl,hl,Yl,yl⟩
  have runG (s : TannerLeaf) : ∃ t ≤ G.graphTime k s,
      FileCall.Returns D d (Fields.word (leafWire s))
        (Fields.word (canonicalWitness k s).graphBytes) t (G.graphSpace k s) := graph s
  have runL (s : TannerLeaf) : ∃ t ≤ L.localTime k s,
      FileCall.Returns E e (Fields.word (leafWire s))
        (Fields.word (canonicalWitness k s).localBytes) t (L.localSpace k s) := local_ s
  obtain ⟨Z,z,A,a,B,b,C,c,V,v,run⟩ :=
    actual_basis_after_charged_searches k D E d e
      (G.graphTime k) (G.graphSpace k) (L.localTime k) (L.localSpace k) runG runL
  exact ⟨Z,z,G,L,A,a,B,b,C,c,V,v,run⟩

#print axioms actual_measured_charged_basis
end SharpETH.GeneralSender.ClauseBank
