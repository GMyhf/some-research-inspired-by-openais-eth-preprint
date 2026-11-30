import Paper7.NativeValueCNFHeader
import Paper7.MainUniformWordFiles
import Paper7.NativeValueProbeRowInput

/-! Physical arithmetic on the arbitrarily large declared-variable field,
including widening and shrinking canonical most-significant-first addresses. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform Numbers CircuitEncoding.Code
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1600000

abbrev Field {α:Type} (s:α→Files.Word) (w a:α→ℕ):=Prints s (fun p=>field (w p) (a p))

theorem wider (w v a:ℕ) (order:w≤v) (small:a<2^w):
    field v a=List.replicate (v-w) false++field w a:=by
  let xs:=List.replicate (v-w) false++field w a
  have size:xs.length=v:=by simp only [xs,List.length_append,List.length_replicate,field_length];omega
  have num:BinaryIndex.value xs=a:=(BinaryIndex.zero_lead _ _).trans (BinaryIndex.field_val _ _ small)
  simpa only [size,num] using BinaryIndex.own xs

theorem widen {α:Type} {s:α→Files.Word} {w v a:α→ℕ} (order:∀p,w p≤v p) (small:∀p,a p<2^w p)
    (w_:N s w) (v_:N s v) (bits:Field s w a):Field s v a:=by
  have pad:Prints s (fun p=>List.replicate (v p-w p) false):=by
    apply ((Capped.totalize (minus v_ w_)).then_ (substitute _ (fun _=>[false]))).congr
    intro p;simp only [←List.map_eq_flatMap,List.map_const',tally,List.length_replicate]
  exact (pad.append bits).congr (fun p=>(wider _ _ _ (order p) (small p)).symm)

theorem shrink {α:Type} {s:α→Files.Word} {w v a:α→ℕ} (order:∀p,w p≤v p) (small:∀p,a p<2^w p)
    (w_:N s w) (v_:N s v) (bits:Field s v a):Field s w a:=by
  let l:=fun p=>List.replicate (v p-w p) false
  let mid:=fun p=>field (w p) (a p)
  have data_:Computes s (fun p=>l p++(mid p++[])):=bits.computes.congr (fun p=>by
    rw [List.append_nil];exact wider _ _ _ (order p) (small p))
  have off:N s (fun p=>(l p).length):=(minus v_ w_).congr (fun p=>congrArg tally (List.length_replicate (a:=false)).symm)
  have size:N s (fun p=>(mid p).length):=w_.congr (fun p=>congrArg tally (field_length ..).symm)
  exact Capped.totalize (between off size data_)

theorem little {α:Type} {s:α→Files.Word} {w a:α→ℕ} (small:∀p,a p<2^w p) (bits:Field s w a):
    Words.Out s w (fun p=>(a p:ℤ)):=by
  apply (bits.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun p=>field (w p) (a p)))).computes.congr
  intro p;simp only [Function.comp_apply,PermissionExposedParameterField.field_reverse _ _ (small p),List.reverse_reverse,Int.cast_natCast,encode_cast]

theorem big {α:Type} {s:α→Files.Word} {w a:α→ℕ} (small:∀p,a p<2^w p)
    (bits:Words.Out s w (fun p=>(a p:ℤ))):Field s w a:=by
  apply (Capped.totalize bits).then_ ((CircuitBlocks.Boundary.Deployment.reverse_file.reindex
    (fun p=>encode (w p) ((a p:ℤ):FinitePrecision.Word (w p)))).congr ?_)
  intro p;simp only [Function.comp_apply,PermissionExposedParameterField.field_reverse _ _ (small p),Int.cast_natCast,encode_cast]

theorem field_add {α:Type} {s:α→Files.Word} {w a b:α→ℕ} (small:∀p,a p+b p<2^w p)
    (left:Field s w a) (right:Field s w b):Field s w (fun p=>a p+b p):=by
  apply big small
  apply (Words.arithmetic s w (fun p=>(a p:ℤ)) (fun p=>(b p:ℤ)) .add
    (little (fun p=>by have:=small p;omega) left) (little (fun p=>by have:=small p;omega) right)).congr
  intro p;simp only [Words.operation,Nat.cast_add]

def Job.room (p:Job):ℕ:=p.b+2
def Job.capacity (p:Job):ℕ:=p.n+3*p.m

theorem fits (p:Job):p.capacity<2^p.room:=by
  have bound:=old_range p
  simp only [Job.capacity,Job.room,pow_add]
  norm_num;omega

theorem room_file:N raw Job.room:=plus width_file.computes (const raw 2)

theorem total_fields {α:Type} (s:α→Files.Word) (p:α→Job) (j:α→ℕ) (lim:∀x,j x≤3*(p x).m)
    (original:Prints s (raw∘p)) (pos:N s j):Field s (Job.room∘p) (fun x=>(p x).n+j x):=by
  have b:=original.then_ (width_file.reindex p)
  have room:=original.computes.then_ (room_file.reindex p)
  have sums(x:α):(p x).n+j x<2^(p x).room:=by have small:=fits (p x);unfold Job.capacity at small;have:=lim x;omega
  have nword:Field s (Job.room∘p) (Job.n∘p):=widen (fun x=>by change (p x).b≤(p x).b+2;omega)
    (fun x=>by have:=old_range (p x);change (p x).n<2^(p x).b;omega) b.computes room
    (original.then_ (variables_binary.reindex p))
  have jword:Field s (Job.room∘p) j:=binaryId s _ _ (Capped.totalize room) (Capped.totalize pos)
    (fun x=>by have:=sums x;change j x<2^(p x).room;omega)
  exact field_add sums nword jword

theorem capacity_file:Field raw Job.room Job.capacity:=
  total_fields raw id (fun p=>3*p.m) (fun _=>le_rfl) (copy raw) (mul (const raw 3) count_file.computes)

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.widen
#print axioms Paper7.NativeValueOracle.CNFPad.total_fields
#print axioms Paper7.NativeValueOracle.CNFPad.capacity_file
