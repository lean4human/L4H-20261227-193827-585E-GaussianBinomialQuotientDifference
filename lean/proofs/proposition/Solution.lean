import Target
import GaussianCounterexample

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have z := h 16 2 16 2 4 2 5 1 (by decide) (by decide) (by decide) (by decide)
    (fun _ => le_rfl) Gauss.dominates
    Gauss.degprod
    Gauss.R Gauss.S Gauss.prodR Gauss.prodS 3
  rw [Gauss.negative] at z
  norm_num at z
