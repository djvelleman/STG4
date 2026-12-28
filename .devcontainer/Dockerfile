FROM mcr.microsoft.com/devcontainers/javascript-node:26-bookworm

# Install the game server (leangame) matching the game's Lean version under `/opt/lean/leangame`
# so the Codespaces `/workspaces` mount does not shadow it. `start-server.sh` symlinks the game
# repo into `/opt/lean/` as a sibling folder. Docker caches this step: if an upstream tag moves,
# rebuild without cache.
COPY lean-toolchain /tmp/lean-toolchain
RUN mkdir -p /opt/lean && chown -R node:node /opt/lean

USER node

RUN version="$(sed -E 's/.*:(v[0-9.]+).*/\1/' /tmp/lean-toolchain)" \
  && git clone --depth 1 --branch "$version" https://github.com/leanprover-community/lean4game.git /opt/lean/leangame \
  && cd /opt/lean/leangame && CYPRESS_INSTALL_BINARY=0 npm ci && npm cache clean --force

# install elan and the Lean toolchain of the game
RUN curl https://elan.lean-lang.org/elan-init.sh -sSf \
  | sh -s -- -y --default-toolchain "$(cat /tmp/lean-toolchain)"
ENV PATH="/home/node/.elan/bin:${PATH}"
