import Paper7.DegreeThreeRelabelDegree

/-! Rename arbitrary finite graph vertices without requiring any
marked signal. This preserves actual incidence and endpoint uniqueness. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Graph
open Equiv
open scoped Classical
variable {V W E:Type} [Fintype V] [Fintype W] [Fintype E]

def unmarked (G:Graph V E):Wired Empty where
  V:=V
  E:=E
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=G
  signal:=⟨Empty.elim,fun x=>Empty.elim x⟩

def rename (G:Graph V E) (e:V≃W):Graph W E:=⟨fun a=>e (G.src a),fun a=>e (G.dst a)⟩

def renameWitness (G:Graph V E) (e:V≃W):Wired.Relabel G.unmarked (G.rename e).unmarked where
  vertex:=e
  edge:=Equiv.refl E
  source _:=rfl
  target _:=rfl
  signal x:=Empty.elim x

theorem rename_loopless (G:Graph V E) (e:V≃W) (h:G.Loopless):(G.rename e).Loopless:=
  (G.renameWitness e).loopless h

theorem rename_subcubic (G:Graph V E) (e:V≃W) (h:G.Subcubic):(G.rename e).Subcubic:=
  (G.renameWitness e).subcubic h

theorem rename_simple (G:Graph V E) (e:V≃W)
    (h:Function.Injective (fun a=>(G.src a,G.dst a))):
    Function.Injective (fun a=>((G.rename e).src a,(G.rename e).dst a)):=
  (G.renameWitness e).simple h

end Paper7.DegreeThreeHamiltonian.Graph
#print axioms Paper7.DegreeThreeHamiltonian.Graph.rename_subcubic
