"""Re-elaborate the public statements using the original host, saturation and minimum definitions."""
from pathlib import Path
import os, subprocess, tempfile, argparse, hashlib
from prove import ROOT, SRC, environment, require

CLAIMS=r"""import CubeIncidence.Answer
open CubeSquare Filter SimpleGraph
noncomputable section

-- Re-express the host and maximality without relying on any layer, choice or score.
example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) :
    Saturated G ↔
    (∀ ⦃x y⦄, G.Adj x y → hammingDist x y = 1) ∧
    (∀ ⦃x a b y⦄, x ≠ b → a ≠ y → G.Adj x a → G.Adj a b →
        G.Adj b y → G.Adj y x → False) ∧
    (∀ H : SimpleGraph (Fin d → Bool), G < H →
        (∀ ⦃x y⦄, H.Adj x y → hammingDist x y = 1) →
        ¬(∀ ⦃x a b y⦄, x ≠ b → a ≠ y → H.Adj x a → H.Adj a b →
             H.Adj b y → H.Adj y x → False)) := by
  unfold Saturated
  simp only [SimpleGraph.le_iff_adj]
  rfl

example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (sat : Saturated G)
    (hd : 4000 ≤ d) :
    (201*d+1000)*2^d ≤ (50*d+1500)*Nat.card G.edgeSet :=
  CubeSquare.Sharp.finite ⟨G,sat,rfl⟩ hd

example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (sat : Saturated G)
    (hd : 5000 ≤ d) : 4*2^d ≤ Nat.card G.edgeSet :=
  CubeSquare.Sharp.four ⟨G,sat,rfl⟩ hd

example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (sat : Saturated G)
    (hd : 310 ≤ d) :
    20253349*d*2^d ≤ 5000000*(d+468)*Nat.card G.edgeSet :=
  CubeSquare.Incidence.finite ⟨G,sat,rfl⟩ hd

example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (sat : Saturated G)
    (hd : 2829800 ≤ d) : 81*2^d ≤ 20*Nat.card G.edgeSet :=
  CubeSquare.Incidence.above405 ⟨G,sat,rfl⟩ hd

example {d : ℕ} (G : SimpleGraph (Fin d → Bool)) (sat : Saturated G)
    (hd : 4000 ≤ d) :
    max ((201*(d:ℝ)+1000)/(50*d+1500)) (20253349*d/(5000000*(d+468))) ≤
      (Nat.card G.edgeSet:ℝ)/2^d :=
  CubeSquare.Incidence.best_of_two ⟨G,sat,rfl⟩ hd

example {d : ℕ} (hd : 765 ≤ d) :
    ∃ G : SimpleGraph (Fin d → Bool), Saturated G ∧ 2*Nat.card G.edgeSet ≤ 11*2^d := by
  obtain ⟨M,⟨G,sat,rfl⟩,bound⟩ := CubeSquare.explicit_upper hd
  exact ⟨G,sat,bound⟩

example : ConstructionTarget := CubeSquare.construction_solved

example (ε : ℝ) (h : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ M : ℕ,
      (Realizes d M ∧ ∀ k, Realizes d k → M ≤ k) ∧
      (20253349/5000000-ε)*2^d ≤ (M:ℝ) ∧ (M:ℝ) ≤ (9/2+ε)*2^d :=
  CubeSquare.Incidence.all_large ε h

end
"""

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    require(hashlib.sha256((SRC/"CubeSquare.lean").read_bytes()).hexdigest()
        =="3f2ff7b74c8e0404b80b3fc2cf2b11135a7c303f62de89476e5d31bcf7339855","Original statement changed")
    cmd,env=environment()
    env["LEAN_PATH"]=os.pathsep.join([str(ROOT/".build/incidence"),str(ROOT/".build/sharp"),str(ROOT/".build/flags"),env["LEAN_PATH"]])
    with tempfile.TemporaryDirectory(dir=ROOT/".build",prefix="statement-") as folder:
        f=Path(folder)/"Claims.lean"
        f.write_text(CLAIMS,encoding="utf-8")
        r=subprocess.run([*cmd,str(f)],cwd=SRC,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         text=True,encoding="utf-8")
        require(r.returncode==0 and not r.stdout.strip(),r.stdout)
    msg=("PASS. Original problem hash and nine direct Lean type checks matched.\n"
         "Host and maximality, finite bounds at d >= 310, 4000, 5000 and 2829800,\n"
         "their maximum from d=4000, construction from d=765,\n"
         "original ConstructionTarget, and both asymptotic inequalities on the exact minimum.\n"
         "No statement here asserts the existence of a limit.\n")
    print(msg,end="")
    out=ROOT/"verification/incidence-statement.txt"
    if args.record:out.write_text(msg,encoding="utf-8")
    elif out.is_file():require(out.read_text(encoding="utf-8")==msg,"Statement report mismatch")
if __name__=="__main__":main()
