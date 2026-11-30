import Paper7.NativeDfsExtensionProfile
import Paper7.NativeDfsGroupFile

/-! Physical addition, multiplication and complete local Taylor interpolation
in the actual chosen extension.  The retained probe count is independent of
the size of the full field. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeBinary NativeDfsGroup NativeDfsLagrange
open NativeDfsRing PermissionCoordinateInput PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
attribute [local irreducible] Prints

theorem field_count : Prints Use.source (fun a=>tally a.field.n) := by
  have bits : Prints Use.source (fun u=>u.field.bytes) := (copy Use.source).second
  have count : Prints Use.source (fun u=>tally (u.field.n+1)) :=
    bits.length_.congr (fun _=>by simp)
  exact count.then_ (predecessor _)

structure Pair where
  use : Use
  x : Element use.field.toProfile use.w
  y : Element use.field.toProfile use.w
def Pair.file (a : Pair) := Files.pair a.use.source
  (Files.pair (data a.use.field.toProfile a.x) (data a.use.field.toProfile a.y))
def Pair.env (a : Pair) : Fin 5→ℕ := ![a.use.w,1,a.use.field.n,2,0]
def Pair.payload (a : Pair) := NativeDfsLagrange.source a.use.field.f a.use.field.monic a.use.field.deg 2 (NativeDfsGroup.pair a.x a.y)

theorem two_rows (a : Pair) : a.payload=data a.use.field.toProfile a.x++data a.use.field.toProfile a.y++modulus a.use.field a.use.w := by
  unfold Pair.payload NativeDfsLagrange.source vectors
  rw [show List.range 2=[0,1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,NativeDfsGroup.pair,if_true,if_neg (by decide:1≠0)]
  rfl

theorem binary (times : Bool) : Prints Pair.file (fun a=>data a.use.field.toProfile (combine times a.x a.y)) := by
  let s := Pair.file
  have ctx : Prints s (Use.source ∘ Pair.use) := (copy s).first
  have w : Prints s (fun a=>tally a.use.w) := ctx.first
  have n := ctx.then_ (field_count.reindex Pair.use)
  have args (j : Fin 5) : Prints s (fun a=>tally (a.env j)) := by
    fin_cases j
    · exact w
    · exact constant s (tally 1)
    · exact n
    · exact constant s (tally 2)
    · exact constant s []
  have xs : Prints s (fun a=>data a.use.field.toProfile a.x) := (copy s).second.first
  have ys : Prints s (fun a=>data a.use.field.toProfile a.y) := (copy s).second.second
  have payload := ((xs.append ys).append (ctx.then_ (modulus_file.reindex Pair.use))).congr (fun a=>(two_rows a).symm)
  have source_ := frame s (by decide:5≤252) Pair.env Pair.payload args payload
  obtain ⟨D,o,F,A,e,clk,write⟩ := PermissionExposedSliceFile.ordinary (kernel times) (by decide:5≤252) (.constant 0) resultSize
  apply source_.raw clk
  intro a
  have actual := write a.env a.payload
  have width : resultSize.eval a.env=NativeJetStore.size a.use.w 1 a.use.field.e := by
    simp only [resultSize,NativeJetStore.sizeT,Term.times_value];rfl
  rw [NativeDfsGroup.kernel,width] at actual
  exact actual.trans (computed times a.use.field.f a.use.field.monic a.use.field.deg (.var (k:=5) 0) (.var 1) (.var 2) a.env rfl a.x a.y)

structure Chart where
  use : Use
  N : ℕ
  d : ℕ
  samples : ℕ→Element use.field.toProfile use.w
  positive : 0<N
  room : N≤2^use.field.e
def Chart.env (a : Chart) : Fin 5→ℕ := ![a.use.w,1,a.use.field.n,a.N,a.d]
def Chart.table (a : Chart) := vectors a.use.w 1 a.use.field.e a.N (fun i=>array a.use.field.f a.use.field.monic a.use.field.deg (a.samples i))
def Chart.file (a : Chart) := Files.pair a.use.source (Files.pair (Files.pair (tally a.N) (tally a.d)) a.table)
def Chart.polynomial (a : Chart) := NativeProbes.interpolate
  (fun i:Fin a.N=>NativeDfsProbe.node a.use.field.f a.use.field.e a.use.w 1 i.val) (fun i=>a.samples i.val)
def Chart.result (a : Chart) := vectors a.use.w 1 a.use.field.e a.d (fun i=>array a.use.field.f a.use.field.monic a.use.field.deg (a.polynomial.coeff i))

theorem chart : Prints Chart.file Chart.result := by
  let s := Chart.file
  have use_ : Prints s (Use.source ∘ Chart.use) := (copy s).first
  have w : Prints s (fun a=>tally a.use.w) := use_.first
  have n := use_.then_ (field_count.reindex Chart.use)
  have header (j : Fin 5) : Prints s (fun a=>tally (a.env j)) := by
    fin_cases j
    · exact w
    · exact constant s (tally 1)
    · exact n
    · exact (copy s).second.first.first
    · exact (copy s).second.first.second
  have table : Prints s Chart.table := (copy s).second.second
  let bytes_ := fun a : Chart=>NativeDfsLagrange.source a.use.field.f a.use.field.monic a.use.field.deg a.N a.samples
  have data_ : Prints s bytes_ := table.append (use_.then_ (modulus_file.reindex Chart.use))
  have file := frame s (by decide:5≤252) Chart.env bytes_ header data_
  obtain ⟨D,o,F,A,e,clk,interp⟩ := NativeDfsLagrange.ordinary
  apply file.raw clk
  intro a
  exact interp a.use.field.f a.use.field.monic a.use.field.n a.use.field.deg inferInstance
    a.use.w 1 a.N a.d a.use.positive (by decide) a.positive a.room a.samples

end Paper7.NativeDfsExtension
