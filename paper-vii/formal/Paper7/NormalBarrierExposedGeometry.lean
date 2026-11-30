import Paper7.NormalBarrierExposedCount
import Paper7.NormalBarrierLocalRecords

/-! One input-independent physical child geometry for every private
polarity of the pinned graph. The only tensor which reads an original
bit is its actual retained unary vertex. All routing tensors and ports
belong to the literal reflected first-level source chart. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open NativeNetwork SourceSeats ExposureSeats PinnedHost OwnerCut DNNF
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

variable {I:Type} [Fintype I] [LinearOrder I] (G:Graph I) (k r b:ℕ)

structure Chart where
  rows: Site G→SourceSeats.Word (k+2) r
  cols: Wire G→SourceSeats.Word (k+2) r
  slots: Wire G×Bool ↪ Segment k r b
  good: ∀e,Core (cell (seat (slots e) 0))
  classEq: ∀e,cell (seat (slots e) 0)=originalClass (own G) rows cols e
  signs: Units slots→Bool
  group: Fin r
  core: ∀v,rows v 0=group

variable {G k r b} (A:Chart G k r b) (R:Type) [CommRing R] (n:ℕ)

abbrev chartNet (z:I→Bool) := source (R:=R) (n:=n) G z A.rows A.cols A.slots A.good A.classEq A.signs A.group
abbrev template := chartNet A R n (fun _=>false)

def pinSite (i:I) : (template A R n).V := Sum.inl ⟨Sum.inl (Sum.inr (Sum.inl i)),A.core _⟩

def chartGeometry : Geometry (template A R n).E ((template A R n).V⊕(template A R n).W) I where
  first e := Sum.inl ((template A R n).left e)
  last e := Sum.inr ((template A R n).right e)
  owner i := Sum.inl (pinSite A R n i)

abbrev Node := (template A R n).V⊕(template A R n).W
abbrev Assignment := (template A R n).E→Bool

def chartValue (v:Node A R n) (z:I→Bool) (x:Assignment A R n) : R := match v with
  | .inl v=>(chartNet A R n z).lval v x
  | .inr w=>(chartNet A R n z).rval w x

theorem chart_edges (v:Node A R n) (z:I→Bool) (x y:Assignment A R n)
    (agree:∀e,(chartGeometry A R n).first e=v ∨ (chartGeometry A R n).last e=v→x e=y e) :
    chartValue A R n v z x=chartValue A R n v z y := by
  cases v with
  | inl v => exact (chartNet A R n z).llocal v x y (fun e h=>agree e (Or.inl (congrArg Sum.inl h)))
  | inr w => exact (chartNet A R n z).rlocal w x y (fun e h=>agree e (Or.inr (congrArg Sum.inr h)))

theorem chart_inputs (v:Node A R n) (z z':I→Bool) (x:Assignment A R n)
    (agree:∀i,(chartGeometry A R n).owner i=v→z i=z' i) :
    chartValue A R n v z x=chartValue A R n v z' x := by
  rcases v with v|p
  · rcases v with ⟨u,hu⟩|w
    · rcases u with i|fill
      · rcases i with i|i|edge
        · rfl
        · have same:=agree i rfl
          have tab : table G R z (.inr (.inl i))=table G R z' (.inr (.inl i)) := by
            funext u; by_cases h:u (unitCopy G i)=z' i <;> simp [table,condition,same,h]
          exact congrFun tab _
        · rfl
      · rfl
    · rfl
  · rfl

theorem chart_private : Private (chartGeometry A R n) (chartValue A R n) :=
  fun v z z' x x' hi he=>(chart_inputs A R n v z z' x hi).trans (chart_edges A R n v z' x x' he)

theorem chart_lift (ψ:R→+*ZMod 2) (φ:TruncatedProbeMenu.Base→+*R) (z:I→Bool) :
    contract (chartGeometry A R n) (fun _=>Bool)
      (portTable (chartGeometry A R n) (fun v z' x=>bitLift ψ (chartValue A R n v z' x))) z=
      if G.pos z then 1 else 0 := by
  rw [port_contraction]
  · simp only [Fintype.prod_sum_type]
    exact source_count ψ G z A.rows A.cols A.slots A.good A.classEq A.signs A.group A.core φ
  · intro v w w' x x' hi he
    exact congrArg (bitLift ψ) (chart_private A R n v w w' x x' hi he)

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.chart_private
#print axioms Paper7.NormalBarrier.ExposedSupport.chart_lift
