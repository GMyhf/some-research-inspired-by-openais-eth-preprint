import Paper7.NormalBarrierBinaryPathGeometry
import Paper7.NormalBarrierBinaryPathLocalSpin
/-! The enlarged native graph reads two independent half-edge masks.
Each end of each numbered link has a different row vertex. Thus a
native incident bit selects precisely its named port in the local table. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open Fingerprint BitPath StatePath
open scoped Classical
theorem different (p:Job) (e:Wire p.a):BitPath.endpoint p.q.host e false≠BitPath.endpoint p.q.host e true:=by
  rcases e with e|i|i|⟨j,h⟩
  · cases wh:BitPath.wireAt p.q.host e with
    | none=>
      intro eq_
      simp only [BitPath.endpoint,wh,Option.elim_none,Sum.inl.injEq] at eq_
      have same:=congrArg Fin.val eq_
      change (p.a.graph.x e).val=p.a.graph.V+(p.a.graph.y e).val at same
      have:= (p.a.graph.x e).isLt;omega
    | some i=>simp [BitPath.endpoint,wh]
  · simp [BitPath.endpoint]
  · simp [BitPath.endpoint]
  · by_cases pos:0<j.val <;>by_cases cap:j.val<Blocks p.a
    · intro same
      simp only [BitPath.endpoint,BitPath.before,BitPath.after,dif_pos pos,dif_pos cap,Sum.inr.injEq,Sum.inl.injEq] at same
      have eq_:=congrArg Fin.val same;change j.val-1=j.val at eq_;omega
    · simp [BitPath.endpoint,BitPath.before,BitPath.after,pos,cap]
    · simp [BitPath.endpoint,BitPath.before,BitPath.after,pos,cap]
    · simp [BitPath.endpoint,BitPath.before,BitPath.after,pos,cap]
def halfBit (p:Job) (σ:Fin (Links p.a*2)→Bool) (e:Wire p.a) (side:Bool):Bool:=σ (half p.a (e,side))
def localBits (p:Job) (v:Vertex p.a) (σ:Fin (Links p.a*2)→Bool):Local (BitPath.endpoint p.q.host) v:=
  fun e side _=>halfBit p σ e side
def reading (p:Job) (v:Vertex p.a) (σ:Fin (Links p.a*2)→Bool):Wire p.a→Bool:=
  BitPath.assembled (BitPath.endpoint p.q.host) v (localBits p v σ)
theorem port_bit (p:Job) (v:Vertex p.a) (σ:Fin (Links p.a*2)→Bool) (e:Wire p.a) (side:Bool)
    (hit:BitPath.endpoint p.q.host e side=v):reading p v σ e=halfBit p σ e side:=by
  have exists_:∃b,BitPath.endpoint p.q.host e b=v:=⟨side,hit⟩
  unfold reading BitPath.assembled
  rw [dif_pos exists_]
  change halfBit p σ e exists_.choose=_
  apply congrArg (halfBit p σ e)
  have equal:=exists_.choose_spec.trans hit.symm
  cases hb:exists_.choose <;>cases side <;>simp only [hb] at equal ⊢
  · exact False.elim (different p e equal)
  · exact False.elim (different p e equal.symm)
theorem nativeRow (p:Job) (v:Vertex p.a) (σ:Fin (Links p.a*2)→Bool):
    QuadraticVerifier.RankReduction.Tape.bit (p.net.lval (vertex p.a v) σ)=
      (graph p.q.host p.seed).table v (localBits p v σ):=by
  let f:=fun v':Vertex p.a=>halfTable (graph p.q.host p.seed) v' (fun e=>σ (half p.a e.val))
  change QuadraticVerifier.RankReduction.Tape.bit (f ((vertex p.a).symm (vertex p.a v)))=_
  rw [Equiv.symm_apply_apply]
  change QuadraticVerifier.RankReduction.Tape.bit (if (graph p.q.host p.seed).table v (localBits p v σ) then (1:Bit) else 0)=_
  cases (graph p.q.host p.seed).table v (localBits p v σ) <;>decide
theorem nativeCol (p:Job) (e:Wire p.a) (σ:Fin (Links p.a*2)→Bool):
    QuadraticVerifier.RankReduction.Tape.bit (p.net.rval (wire p.a e) σ)=decide (halfBit p σ e false=halfBit p σ e true):=by
  let f:=fun u:Wire p.a=>if halfBit p σ u false=halfBit p σ u true then (1:Bit) else 0
  change QuadraticVerifier.RankReduction.Tape.bit (f ((wire p.a).symm (wire p.a e)))=_
  rw [Equiv.symm_apply_apply]
  by_cases h:halfBit p σ e false=halfBit p σ e true <;>simp [f,h,QuadraticVerifier.RankReduction.Tape.bit]
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.port_bit
